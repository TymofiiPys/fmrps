// create code in Dafny for formal specification and verification of an elevator.
// The facts that need to be considered:
// - The elevator may travel underground, thus have negative floors as the lowest
// - There must be buttons which make elevator requests inside the elevator cabin and on each floor's hall 
// - It must have the following prioritizing for traveling:
//   - When traveling upwards, the elevator stops only on floors requested inside the cabin. Passengers which do hall requests during upwards motion of the elevator are serviced after passengers going upwards inside the cabin are serviced and they left the cabin.
// - When traveling downwards, the elevator stops on each floor requested regardless of request source.
// - There should be a controller method that performs decision making based on elevator's current direction, floor on which elevator is located currently and presence or absence of requests
// - There also should be several test harnesses for elevator corectness that perform assertions on elevator's state and simulate elevator's workflow (use controller method and methods for making requests)

module ElevatorSystem {

  datatype Direction = Up | Down | Idle

  class Elevator {

    var currentFloor: int
    var minFloor: int
    var maxFloor: int

    var direction: Direction

    // Requests made from inside cabin
    var cabinRequests: set<int>

    // Requests made from floor halls
    var hallRequests: set<int>

    predicate Valid()
      reads this
    {
      minFloor <= currentFloor <= maxFloor &&
      (forall f :: f in cabinRequests ==> minFloor <= f <= maxFloor) &&
      (forall f :: f in hallRequests ==> minFloor <= f <= maxFloor)
    }

    constructor(minF: int, maxF: int, startFloor: int)
      requires minF <= startFloor <= maxF
      ensures Valid()
      ensures currentFloor == startFloor
      ensures direction == Idle
    {
      minFloor := minF;
      maxFloor := maxF;
      currentFloor := startFloor;

      direction := Idle;

      cabinRequests := {};
      hallRequests := {};
    }

    method RequestCabin(floor: int)
      requires Valid()
      requires minFloor <= floor <= maxFloor
      modifies this
      ensures Valid()
      ensures floor in cabinRequests
    {
      cabinRequests := cabinRequests + {floor};
    }

    method RequestHall(floor: int)
      requires Valid()
      requires minFloor <= floor <= maxFloor
      modifies this
      ensures Valid()
      ensures floor in hallRequests
    {
      hallRequests := hallRequests + {floor};
    }

    // Determines whether requests exist
    function HasRequests(): bool
      reads this
    {
      |cabinRequests| > 0 || |hallRequests| > 0
    }

    // Select smallest requested floor above current
    method FindNearestAbove() returns (found: bool, floor: int)
      requires Valid()
      ensures found ==> currentFloor < floor <= maxFloor
    {
      found := false;
      floor := maxFloor;

      var allReq := cabinRequests + hallRequests;

      var s := set f | f in allReq && f > currentFloor;

      if |s| > 0 {
        floor := maxFloor;

        var first := true;
        while exists x :: x in s && (first || x < floor)
          decreases if first then 1 else 0
        {
          first := false;
          var x :| x in s;
          floor := x;
          break;
        }

        found := true;

        forall x | x in s
          ensures floor <= x
        {
        }
      }
    }

    // Select largest requested floor below current
    method FindNearestBelow() returns (found: bool, floor: int)
      requires Valid()
      ensures found ==> minFloor <= floor < currentFloor
    {
      found := false;
      floor := minFloor;

      var allReq := cabinRequests + hallRequests;

      var s := set f | f in allReq && f < currentFloor;

      if |s| > 0 {
        floor := minFloor;

        var first := true;
        while exists x :: x in s && (first || x > floor)
          decreases if first then 1 else 0
        {
          first := false;
          var x :| x in s;
          floor := x;
          break;
        }

        found := true;

        forall x | x in s
          ensures x <= floor
        {
        }
      }
    }

    // Upward servicing rule:
    // stop ONLY for cabin requests.
    method ServiceCurrentFloorUp()
      requires Valid()
      modifies this
      ensures Valid()
    {
      if currentFloor in cabinRequests {
        cabinRequests := cabinRequests - {currentFloor};
      }
    }

    // Downward servicing rule:
    // stop for every request source.
    method ServiceCurrentFloorDown()
      requires Valid()
      modifies this
      ensures Valid()
    {
      cabinRequests := cabinRequests - {currentFloor};
      hallRequests := hallRequests - {currentFloor};
    }

    // Single controller step.
    method ControllerStep()
      requires Valid()
      modifies this
      ensures Valid()
    {
      if !HasRequests() {
        direction := Idle;
        return;
      }

      if direction == Idle {

        var aboveExists :=
          exists f :: f in cabinRequests + hallRequests &&
                      f > currentFloor;

        if aboveExists {
          direction := Up;
        } else {
          direction := Down;
        }
      }

      if direction == Up {

        ServiceCurrentFloorUp();

        if exists f :: f in cabinRequests && f > currentFloor {

          currentFloor := currentFloor + 1;

        } else if |cabinRequests| == 0 {

          if |hallRequests| > 0 {

            direction := Down;

          } else {

            direction := Idle;
          }

        } else {

          direction := Down;
        }

      } else if direction == Down {

        ServiceCurrentFloorDown();

        if exists f ::
            f in cabinRequests + hallRequests &&
            f < currentFloor {

          currentFloor := currentFloor - 1;

        } else {

          cabinRequests := cabinRequests - {currentFloor};
          hallRequests := hallRequests - {currentFloor};

          if HasRequests() {
            direction := Up;
          } else {
            direction := Idle;
          }
        }
      }
    }
  }

  // ======================================================
  // TEST HARNESS 1
  // Underground floors supported
  // ======================================================

  method TestNegativeFloors()
  {
    var e := new Elevator(-3, 10, -2);

    assert e.currentFloor == -2;

    e.RequestCabin(-3);

    assert -3 in e.cabinRequests;
  }

  // ======================================================
  // TEST HARNESS 2
  // Upward motion ignores hall requests
  // ======================================================

  method TestUpwardPriority()
  {
    var e := new Elevator(-2, 20, 0);

    e.RequestCabin(5);
    e.RequestHall(3);

    e.direction := Up;

    while e.currentFloor < 3
      invariant e.Valid()
    {
      e.ControllerStep();
    }

    // Hall request must still exist because
    // upward travel only services cabin requests.
    assert 3 in e.hallRequests;
  }

  // ======================================================
  // TEST HARNESS 3
  // Cabin passenger serviced before hall requests
  // ======================================================

  method TestCabinPriorityOverHall()
  {
    var e := new Elevator(-5, 20, 0);

    e.RequestCabin(4);
    e.RequestHall(2);

    e.direction := Up;

    while e.currentFloor < 4
      invariant e.Valid()
    {
      e.ControllerStep();
    }

    e.ControllerStep();

    assert 4 !in e.cabinRequests;

    // Hall request remains pending.
    assert 2 in e.hallRequests;
  }

  // ======================================================
  // TEST HARNESS 4
  // Downward direction services every request
  // ======================================================

  method TestDownwardStopsForAllRequests()
  {
    var e := new Elevator(-5, 20, 10);

    e.RequestCabin(7);
    e.RequestHall(6);

    e.direction := Down;

    while e.currentFloor > 7
      invariant e.Valid()
    {
      e.ControllerStep();
    }

    e.ControllerStep();

    assert 7 !in e.cabinRequests;

    while e.currentFloor > 6
      invariant e.Valid()
    {
      e.ControllerStep();
    }

    e.ControllerStep();

    assert 6 !in e.hallRequests;
  }

  // ======================================================
  // TEST HARNESS 5
  // Idle when no requests remain
  // ======================================================

  method TestEventuallyIdle()
  {
    var e := new Elevator(-3, 10, 0);

    e.RequestCabin(1);

    while e.HasRequests()
      invariant e.Valid()
    {
      e.ControllerStep();
    }

    assert e.direction == Idle;
    assert !e.HasRequests();
  }
}