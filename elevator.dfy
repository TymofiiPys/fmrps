datatype Direction = Up | Down | Stationary

class Elevator {
  // For simplicity, could be 1, but when assuming
  // the elevator might go to "negative" floors like underground parking
  // let's make minFloor assignable in the constructor.
  // I also made a constructor for that simple case when minFloor is 1.
  const minFloor: int
  const maxFloor: int

  var curFloor: int
  var direction: Direction
  var doorsOpen: bool

  // button requests - *Requests[i] is true if button for that floor has been pressed, false otherwise
  var cabinRequests: map<int, bool>
  var hallRequests: map<int, bool>

  predicate Valid()
    reads this
  {
    minFloor <= curFloor <= maxFloor &&
    // mustn't move with doors open
    (doorsOpen ==> direction == Stationary) &&
    (forall f : int :: minFloor <= f <= maxFloor ==> f in cabinRequests.Keys) &&
    (forall f : int :: minFloor <= f <= maxFloor ==> f in hallRequests.Keys)
  }

  constructor (minFloor: int, maxFloor:int)
    requires minFloor <= maxFloor
    // no requirement for min- and maxFloor being positive
    // as the elevator might be underground
    ensures Valid()
    ensures curFloor == minFloor
    ensures !doorsOpen
    ensures direction == Stationary
    ensures this.maxFloor == maxFloor
    ensures this.minFloor == minFloor
    ensures forall f :: minFloor <= f <= maxFloor <==> f in cabinRequests.Keys && f in hallRequests.Keys
    ensures forall f :: minFloor <= f <= maxFloor ==> !cabinRequests[f] && !hallRequests[f]
  {
    this.minFloor := minFloor;
    this.maxFloor := maxFloor;

    curFloor := minFloor;
    doorsOpen := false;
    direction := Stationary;

    // request maps initialized to empty
    var initCabin: map<int, bool> := map[];
    var initHall: map<int, bool> := map[];

    var i := minFloor;
    while i <= maxFloor
      invariant minFloor <= i <= maxFloor + 1
      invariant forall k :: minFloor <= k < i <==> k in initCabin.Keys && k in initHall.Keys
      invariant forall k :: k in initCabin.Keys ==> !initCabin[k]
      invariant forall k :: k in initHall.Keys ==> !initHall[k]
    {
      initCabin := initCabin[i := false];
      initHall := initHall[i := false];
      i := i + 1;
    }

    cabinRequests := initCabin;
    hallRequests := initHall;
  }

  // constructor where we state only number of floors and assume
  // floor 1 as the lowest one
  constructor Simple(nFloors: nat)
    requires nFloors > 0
    ensures Valid()
    ensures curFloor == 1
    ensures !doorsOpen
    ensures direction == Stationary
    ensures maxFloor == nFloors
    ensures minFloor == 1
    ensures forall f :: 1 <= f <= nFloors <==> f in cabinRequests.Keys && f in hallRequests.Keys
    ensures forall f :: 1 <= f <= nFloors ==> !cabinRequests[f] && !hallRequests[f]
  {
    minFloor := 1;
    maxFloor := nFloors;

    curFloor := minFloor;
    doorsOpen := false;
    direction := Stationary;

    // request maps initialized to empty
    var initCabin: map<int, bool> := map[];
    var initHall: map<int, bool> := map[];

    var i := 1;
    while i <= nFloors
      invariant 1 <= i <= nFloors + 1
      invariant forall k :: 1 <= k < i <==> k in initCabin.Keys && k in initHall.Keys
      invariant forall k :: k in initCabin.Keys ==> !initCabin[k]
      invariant forall k :: k in initHall.Keys ==> !initHall[k]
     {
      initCabin := initCabin[i := false];
      initHall := initHall[i := false];
      i := i + 1;
    }

    cabinRequests := initCabin;
    hallRequests := initHall;
  }

  // Check if there's someone for whom the elevator must travel...
  predicate HasCabinRequestsAbove() reads this requires Valid() {
    exists f :: curFloor < f <= maxFloor && f in cabinRequests && cabinRequests[f]
  }

  predicate HasHallRequestsAbove() reads this requires Valid() {
    exists f :: curFloor < f <= maxFloor && f in hallRequests && hallRequests[f]
  }

  predicate HasRequestsBelow() reads this requires Valid() {
    (exists f :: minFloor <= f < curFloor && f in cabinRequests && cabinRequests[f]) ||
    (exists f :: minFloor <= f < curFloor && f in hallRequests && hallRequests[f])
  }


  // Passenger presses button: methods for cabin button press and hall button press
  method PressCabinButton(floor: int)
    requires Valid() 
    requires minFloor <= floor <= maxFloor
    modifies this
    ensures Valid()
    ensures curFloor == old(curFloor) && doorsOpen == old(doorsOpen) && direction == old(direction)
    ensures hallRequests == old(hallRequests)
    ensures curFloor != floor ==> cabinRequests == old(cabinRequests)[floor := true]
  {
    // we won't have to move the elevator if we are already
    // on the requested floor
    if curFloor != floor {
      cabinRequests := cabinRequests[floor := true];
    }
  }

  method PressHallButton(floor: int)
    requires Valid() 
    requires minFloor <= floor <= maxFloor
    modifies this
    ensures Valid() 
    ensures curFloor == old(curFloor) && direction == old(direction)
    ensures curFloor != floor ==> hallRequests == old(hallRequests)[floor := true]
    ensures curFloor == floor && doorsOpen ==> direction == Stationary && doorsOpen
    ensures !(curFloor == floor && direction == Stationary) ==> doorsOpen == old(doorsOpen) && cabinRequests == old(cabinRequests)
  {
    if curFloor != floor {
      hallRequests := hallRequests[floor := true];
    } else if curFloor == floor && direction == Stationary {
      OpenAndService();
    }
  }

  // Motion
  method MoveUp()
    requires Valid()
    requires !doorsOpen
    requires minFloor <= curFloor < maxFloor
    //requires HasRequestsAbove()
    requires HasCabinRequestsAbove() || HasHallRequestsAbove()
    modifies this
    ensures Valid()
    ensures curFloor == old(curFloor) + 1
    ensures direction == Up
    //ensures requests == old(requests)
    ensures cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)
    ensures !doorsOpen
  {
    direction := Up;
    curFloor := curFloor + 1;
  }

  method MoveDown()
    requires Valid()
    requires !doorsOpen
    requires minFloor < curFloor <= maxFloor
    requires HasRequestsBelow()
    modifies this
    ensures Valid()
    ensures curFloor == old(curFloor) - 1
    ensures direction == Down
    //ensures requests == old(requests)
    ensures cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)
  {
    direction := Down;
    curFloor := curFloor - 1;
  }

 
  // Doors methods-actions
  method OpenAndService()
    requires Valid()
    requires direction == Stationary
    // requires !doorsOpen
    modifies this
    ensures Valid()
    ensures doorsOpen
    ensures direction == Stationary
    //ensures requests == old(requests)[curFloor := false]
    ensures cabinRequests == old(cabinRequests)[curFloor := false]
    ensures hallRequests == old(hallRequests)[curFloor := false]
    ensures curFloor == old(curFloor)
  {
    doorsOpen := true;
    //requests := requests[curFloor := false];
    cabinRequests := cabinRequests[curFloor := false];
    hallRequests := hallRequests[curFloor := false];
  }

  method CloseDoors()
    requires Valid()
    requires doorsOpen
    modifies this
    ensures Valid()
    ensures !doorsOpen
    ensures curFloor == old(curFloor)
    ensures direction == old(direction)
    //ensures requests == old(requests)
    ensures cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)
  {
    doorsOpen := false;
  }

  // a kind of controller
  method Tick()
    requires Valid()
    modifies this
    ensures Valid()

    // 1. Stopped at a requested floor -> Open and service
    ensures (old(direction) == Stationary && (old(cabinRequests)[old(curFloor)] || old(hallRequests)[old(curFloor)])) ==>
       doorsOpen && curFloor == old(curFloor) && direction == Stationary && 
       cabinRequests == old(cabinRequests)[old(curFloor) := false] && hallRequests == old(hallRequests)[old(curFloor) := false]

    // 2. Stationary closing doors to service a lower request
    ensures (old(direction) == Stationary && old(doorsOpen) && !old(cabinRequests)[old(curFloor)] && !old(hallRequests)[old(curFloor)] && old(HasRequestsBelow())) ==>
       !doorsOpen && curFloor == old(curFloor) && direction == Stationary && cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)

    // 3. Stationary -> moving down, if there are requests
    ensures (old(direction) == Stationary && !old(doorsOpen) && !old(cabinRequests)[old(curFloor)] && !old(hallRequests)[old(curFloor)] && old(HasRequestsBelow())) ==>
       direction == Down && curFloor == old(curFloor) - 1 && !doorsOpen && cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)

    // 4. Stationary -> moving up, if there are requests
    ensures (old(direction) == Stationary && !old(doorsOpen) && !old(cabinRequests)[old(curFloor)] && !old(hallRequests)[old(curFloor)] && !old(HasRequestsBelow()) && (old(HasCabinRequestsAbove()) || old(HasHallRequestsAbove()))) ==>
       direction == Up && curFloor == old(curFloor) + 1 && !doorsOpen && cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)

    // 5. Moving up, no local cabin call, but calls exist further above -> do not stop and move on
    ensures (old(direction) == Up && !old(cabinRequests)[old(curFloor)] && (old(HasCabinRequestsAbove()))) ==>
       direction == Up && curFloor == old(curFloor) + 1 && !doorsOpen && cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)

    // 5.5 Moving up, no local cabin call, but cabin calls exist further above -> do not stop and move on
    ensures (old(direction) == Up && !old(hallRequests)[old(curFloor)] && !old(cabinRequests)[old(curFloor)] && old(HasHallRequestsAbove())) ==>
       direction == Up && curFloor == old(curFloor) + 1 && !doorsOpen && cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)

    // 6. Upward target check: Halt because we hit an active cabin call
    ensures (old(direction) == Up && old(cabinRequests)[old(curFloor)]) ==>
       direction == Stationary && curFloor == old(curFloor) && !doorsOpen && cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)

    // 7. Upward target check: No cabin calls above, stop for local hall call or because there's no calls remaining above at all
    ensures (old(direction) == Up && !old(HasCabinRequestsAbove()) && (old(hallRequests)[old(curFloor)] || !old(HasHallRequestsAbove()))) ==>
       direction == Stationary && curFloor == old(curFloor) && !doorsOpen && cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)

    // 8. Downward target check: Equal priority -> Stop if EITHER cabin or hall buttons are requested on this floor
    ensures (old(direction) == Down && (old(cabinRequests)[old(curFloor)] || old(hallRequests)[old(curFloor)] || !old(HasRequestsBelow()))) ==>
       direction == Stationary && curFloor == old(curFloor) && !doorsOpen && cabinRequests == old(cabinRequests) && hallRequests == old(hallRequests)
  {
    if direction == Stationary {
    // if elevator has no requests at all at first, then gets requests on floors below and above, it moves downwards first.
      if cabinRequests[curFloor] || hallRequests[curFloor] {
        OpenAndService();
      }
      else if HasRequestsBelow() {
        if doorsOpen {
          CloseDoors();
        } else
        {
          MoveDown();
        }
      } 
      else if HasCabinRequestsAbove() || HasHallRequestsAbove() {
        if doorsOpen {
          CloseDoors();
        }
        else {
          MoveUp();
        }
      } 
    } else if direction == Up {
      // Move upwards until we reach the highest floor where the elevator is requested.
      // Except when there are requests made in the cabin. Then elevator stops on each requested floor from the cabin
      if cabinRequests[curFloor] {
        direction := Stationary;
      } else if HasCabinRequestsAbove() {
        MoveUp();
      } else if hallRequests[curFloor] || !HasHallRequestsAbove() {
        direction := Stationary;
      } else {
        MoveUp();
      }
    } else if direction == Down {
      // Move downwards, stopping on each floor requested on the way to the lowest floor requested
      if cabinRequests[curFloor] || hallRequests[curFloor] || !HasRequestsBelow() {
        direction := Stationary;
      } else {
        MoveDown();
      }
    }
  }
}

method PrioritizationTest() {
  var elevator := new Elevator.Simple(3);
  
  // Passenger inside the cabin wants to go to Floor 3
  elevator.PressCabinButton(3);
  // Waiting passenger standing in the hallway at Floor 2 calls the elevator
  elevator.PressHallButton(2);
  
  // Setup verification facts for initial step
  assert elevator.curFloor == 1;
  assert elevator.cabinRequests[3] == true;
  assert elevator.hallRequests[2] == true;
  assert elevator.cabinRequests[1] == false && elevator.hallRequests[1] == false;
  assert !elevator.HasRequestsBelow();

  // Tick 1: Commences upward travel
  elevator.Tick();
  assert elevator.curFloor == 2;
  assert elevator.direction == Up;

  // --- THE CRITICAL CHECK ---
  // The elevator is currently passing Floor 2. 
  // Floor 2 has an active hall request, but we have a pending cabin request on Floor 3.
  assert elevator.hallRequests[2] == true;
  assert elevator.cabinRequests[2] == false;
  assert elevator.HasCabinRequestsAbove(); 

  // Tick 2: The controller prioritizes the cabin passenger and flies right past Floor 2!
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.direction == Up;

  // Now at Floor 3, there are no more cabin requests above.
  assert !elevator.HasCabinRequestsAbove();
  assert elevator.cabinRequests[3] == true;

  // Tick 3: Reached cabin destination, cuts engine power to stop
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.direction == Stationary;

  // Tick 4: Opens doors on Floor 3 and cleanly discharges the internal passenger
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.doorsOpen == true;
  assert elevator.cabinRequests[3] == false;

  // --- RETURNING FOR HALL CALLS ---
  // Floor 2's hallway request is still active and waiting below us
  assert elevator.hallRequests[2] == true;
  assert elevator.HasRequestsBelow();

  // Tick 5: System closes doors to address the downward queue
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.doorsOpen == false;
  
  // Tick 6: Commences downward movement
  elevator.Tick();
  assert elevator.curFloor == 2;
  assert elevator.direction == Down;

  // Tick 7: Downward priority is equal, so it stops for the hallway request on Floor 2
  elevator.Tick();
  assert elevator.curFloor == 2;
  assert elevator.direction == Stationary;

  // Tick 8: Opens doors and successfully services the hallway call
  elevator.Tick();
  assert elevator.curFloor == 2;
  assert elevator.doorsOpen == true;
  assert elevator.hallRequests[2] == false; // All clear!
}

method test() {
  var el := new Elevator(1, 25);
  // el.PressCabinButton(4);

  // 1. Initialize a 3-floor elevator system
  var elevator := new Elevator.Simple(3);
  assert elevator.curFloor == 1;
  assert elevator.doorsOpen == false;
  assert elevator.direction == Stationary;

  // 2. A user on Floor 3 presses the hall call button
  elevator.PressHallButton(3);
  assert elevator.doorsOpen == false;
  assert elevator.hallRequests[3] == true;
  assert elevator.direction == Stationary;
  assert elevator.curFloor == 1; // Still grounded at floor 1

  // 3. System detects request above, moves up
  elevator.Tick();
  assert elevator.doorsOpen == false;
  assert elevator.curFloor == 2;
  assert elevator.direction == Up;
  assert elevator.HasHallRequestsAbove();
  assert !elevator.HasCabinRequestsAbove();

  // 4. elevator keeps moving up
  elevator.Tick();
  //assert elevator.curFloor == 3;
  assert elevator.direction == Up;

  // 5. elevator stops
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.direction == Stationary;
  assert elevator.doorsOpen == false;

  // 6. doors open
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.direction == Stationary;
  assert elevator.doorsOpen == true;
  assert elevator.hallRequests[3] == false;
}

method ComplexTest() {
  // Setup a 3-floor building. Elevator starts at floor 1, doors closed.
  var elevator := new Elevator(1, 3);
  
  // Simulate concurrent user actions: passengers request Floor 2 AND Floor 3
  elevator.PressHallButton(2);
  elevator.PressCabinButton(3);
  
  // Verify the baseline request grid configuration
  assert elevator.curFloor == 1;
  assert elevator.hallRequests[1] == false;
  assert elevator.hallRequests[2] == true;
  assert elevator.cabinRequests[3] == true;

  // Prompt the verifier on the look-ahead state before updating
  assert !elevator.HasRequestsBelow();
  assert elevator.HasHallRequestsAbove();

  // Tick 1: Stationary + requests above + doors closed -> Moves Up to floor 2
  elevator.Tick();
  assert elevator.curFloor == 2;
  assert elevator.direction == Up;
  assert elevator.HasCabinRequestsAbove(); // Floor 3 is still active above us

  // Tick 2: Continues cruising past Floor 2 up to Floor 3
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.direction == Up;

  // At Floor 3, there are no more requests higher up.
  assert !elevator.HasCabinRequestsAbove();
  assert elevator.cabinRequests[3] == true;

  // Tick 3: Reached peak request floor -> Cuts power, switches to Stationary
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.direction == Stationary;
  assert elevator.doorsOpen == false;

  // Tick 4: Opens doors on Floor 3 and satisfies the call
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.doorsOpen == true;
  assert elevator.hallRequests[3] == false; // Fulfills floor 3 request
  // Floor 2 is still waiting below us.
  assert elevator.hallRequests[2] == true;
  assert elevator.HasRequestsBelow();

  // Tick 5: Doors open, no local call, but request below -> Closes doors
  elevator.Tick();
  assert elevator.curFloor == 3;
  assert elevator.doorsOpen == false;
  assert elevator.direction == Stationary;
  assert elevator.HasRequestsBelow();

  // Tick 6: Doors closed, call below -> Commences downward travel
  elevator.Tick();
  assert elevator.curFloor == 2;
  assert elevator.direction == Down;

  // Tick 7: Moving Down + current floor requested -> Halts engine to stop at floor 2
  elevator.Tick();
  assert elevator.curFloor == 2;
  assert elevator.direction == Stationary;
  assert elevator.doorsOpen == false;

  // Tick 8: Opens doors on Floor 2 and clears out the final pending call mapping
  elevator.Tick();
  assert elevator.curFloor == 2;
  assert elevator.doorsOpen == true;
  assert elevator.hallRequests[2] == false; // All requests completely serviced!
}

// stuff that does not pass verification
method doesntPass() {
  // maxFloor is less than minFloor
  //var el :=  new Elevator(-1, -4);
  // nFloors is < 0
  // var el := new Elevator.Simple(-1);

  //var el := new Elevator(1, 25);
  // pressing floor which is outside of elevator's floor range
  // el.PressCabinButton(26);
  // el.PressHallButton(-1);
}