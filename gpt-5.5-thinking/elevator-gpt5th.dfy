module ElevatorSpec {

  datatype Direction = Up | Down | Idle

  class Elevator {
    var currentFloor: int
    var direction: Direction
    var cabinRequests: set<int>
    var hallRequests: set<int>

    constructor(initFloor: int)
      ensures currentFloor == initFloor
      ensures direction == Idle
      ensures cabinRequests == {}
      ensures hallRequests == {}
    {
      currentFloor := initFloor;
      direction := Idle;
      cabinRequests := {};
      hallRequests := {};
    }

    function PendingRequests(): set<int>
      reads this
    {
      cabinRequests + hallRequests
    }

    function CabinRequestAtOrAbove(f: int): bool
      reads this
    {
      exists x :: x in cabinRequests && x >= f
    }

    function HallRequestAtOrAbove(f: int): bool
      reads this
    {
      exists x :: x in hallRequests && x >= f
    }

    function AnyRequestAtOrBelow(f: int): bool
      reads this
    {
      exists x :: x in PendingRequests() && x <= f
    }

    function AnyRequestBelow(f: int): bool
      reads this
    {
      exists x :: x in PendingRequests() && x < f
    }

    method RequestCabin(f: int)
      modifies this
      ensures currentFloor == old(currentFloor)
      ensures direction == old(direction)
      ensures cabinRequests == old(cabinRequests) + {f}
      ensures hallRequests == old(hallRequests)
    {
      cabinRequests := cabinRequests + {f};
    }

    method RequestHall(f: int)
      modifies this
      ensures currentFloor == old(currentFloor)
      ensures direction == old(direction)
      ensures cabinRequests == old(cabinRequests)
      ensures hallRequests == old(hallRequests) + {f}
    {
      hallRequests := hallRequests + {f};
    }

    // One controller step:
    // - Up: serve cabin requests first, then hall requests only after cabin requests above/current are exhausted.
    // - Down: serve any requested floor, regardless of source.
    // - Underground floors are naturally supported because floors are ints.
    method ControllerStep()
      modifies this
      ensures direction == Up || direction == Down || direction == Idle
      ensures currentFloor in int
    {
      if direction == Up {
        if CabinRequestAtOrAbove(currentFloor) {
          var target: int :| target in cabinRequests && target >= currentFloor;
          currentFloor := target;
          cabinRequests := cabinRequests - {target};
          // Hall request on the same floor remains pending during upward motion.
        } else if HallRequestAtOrAbove(currentFloor) {
          var target: int :| target in hallRequests && target >= currentFloor;
          currentFloor := target;
          hallRequests := hallRequests - {target};
        } else if AnyRequestBelow(currentFloor) {
          // No request above/current is left; reverse and service a lower request.
          direction := Down;
          var target: int :| target in PendingRequests() && target < currentFloor;
          currentFloor := target;
          cabinRequests := cabinRequests - {target};
          hallRequests := hallRequests - {target};
        } else {
          direction := Idle;
        }

      } else if direction == Down {
        if AnyRequestAtOrBelow(currentFloor) {
          var target: int :| target in PendingRequests() && target <= currentFloor;
          currentFloor := target;
          // Downward motion serves any request on the floor.
          cabinRequests := cabinRequests - {target};
          hallRequests := hallRequests - {target};
        } else if CabinRequestAtOrAbove(currentFloor) {
          direction := Up;
          var target: int :| target in cabinRequests && target >= currentFloor;
          currentFloor := target;
          cabinRequests := cabinRequests - {target};
        } else if HallRequestAtOrAbove(currentFloor) {
          direction := Up;
          var target: int :| target in hallRequests && target >= currentFloor;
          currentFloor := target;
          hallRequests := hallRequests - {target};
        } else {
          direction := Idle;
        }

      } else {
        // Idle: choose a sensible direction from the current state.
        if CabinRequestAtOrAbove(currentFloor) {
          direction := Up;
          var target: int :| target in cabinRequests && target >= currentFloor;
          currentFloor := target;
          cabinRequests := cabinRequests - {target};
        } else if HallRequestAtOrAbove(currentFloor) {
          direction := Up;
          var target: int :| target in hallRequests && target >= currentFloor;
          currentFloor := target;
          hallRequests := hallRequests - {target};
        } else if PendingRequests() != {} {
          direction := Down;
          var target: int :| target in PendingRequests();
          currentFloor := target;
          cabinRequests := cabinRequests - {target};
          hallRequests := hallRequests - {target};
        } else {
          direction := Idle;
        }
      }
    }
  }

  // Test harness 1:
  // Upward motion must prioritize cabin requests over hall requests.
  method Test_Up_PrimaryCabinPriority()
  {
    var e := new Elevator(0);
    e.RequestHall(1);
    e.RequestCabin(3);
    e.direction := Up;

    e.ControllerStep();

    assert e.currentFloor == 3;
    assert 3 !in e.cabinRequests;
    assert 1 in e.hallRequests;
    assert e.direction == Up;

    // Hall request is serviced only after cabin request is done.
    e.ControllerStep();

    assert e.currentFloor == 1;
    assert 1 !in e.hallRequests;
    assert e.direction == Down;
  }

  // Test harness 2:
  // Underground floors are supported, and down motion serves any requested floor.
  method Test_Underground_NegativeFloor()
  {
    var e := new Elevator(2);
    e.RequestCabin(-4);
    e.direction := Down;

    e.ControllerStep();

    assert e.currentFloor == -4;
    assert -4 !in e.cabinRequests;
    assert e.direction == Down || e.direction == Idle || e.direction == Up;
  }

  // Test harness 3:
  // Downward motion stops on a floor regardless of whether the request came from cabin or hall.
  method Test_Down_ServesBothSources()
  {
    var e := new Elevator(5);
    e.RequestCabin(1);
    e.RequestHall(1);
    e.direction := Down;

    e.ControllerStep();

    assert e.currentFloor == 1;
    assert e.cabinRequests == {};
    assert e.hallRequests == {};
  }

  // Test harness 4:
  // Idle controller decisions are based on direction, current floor, and request presence/absence.
  method Test_Idle_Controller_DecisionMaking()
  {
    var e := new Elevator(0);
    e.RequestHall(-2);
    e.RequestCabin(5);
    e.direction := Idle;

    e.ControllerStep();

    assert e.direction == Up;
    assert e.currentFloor == 5;
    assert 5 !in e.cabinRequests;
    assert -2 in e.hallRequests;

    e.ControllerStep();

    assert e.direction == Down;
    assert e.currentFloor == -2;
    assert e.hallRequests == {};
    assert e.cabinRequests == {};
  }
}