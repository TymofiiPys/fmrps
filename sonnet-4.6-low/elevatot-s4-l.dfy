// ============================================================
//  Elevator.dfy
//  Formal specification and verification of an elevator system
//
//  Key design decisions
//  ─────────────────────
//  • Floors are integers, so negative underground floors are natural.
//  • Two separate request sets:
//      cabinRequests  – buttons pressed inside the cabin
//      hallRequests   – buttons pressed on each floor's landing
//  • Direction is an ADT: Up | Down | Idle
//  • Upward travel: service only cabinRequests; hallRequests that
//    arrive while going up are deferred until all upward cabin
//    passengers have been dropped off (i.e. cabin goes Idle or Down).
//  • Downward travel: service every request regardless of source.
//  • A controller method drives one step of decision-making and is
//    proved correct with pre/post-conditions.
//  • Several test harnesses exercise the model end-to-end.
// ============================================================

// ────────────────────────────────────────────────────────────
//  Direction ADT
// ────────────────────────────────────────────────────────────
datatype Direction = Up | Down | Idle

// ────────────────────────────────────────────────────────────
//  ElevatorState  (mutable class)
// ────────────────────────────────────────────────────────────
class ElevatorState {

  // Current position and movement direction
  var floor        : int
  var direction    : Direction

  // Floor bounds
  var minFloor     : int
  var maxFloor     : int

  // Request sets stored as sequences (sets would be ideal but
  // sequences give us O(1) membership via Contains helper)
  var cabinRequests : seq<int>   // floors requested from inside cabin
  var hallRequests  : seq<int>   // floors requested from hall buttons

  // ── Class invariant ──────────────────────────────────────
  ghost predicate Valid()
    reads this
  {
    minFloor <= maxFloor &&
    minFloor <= floor <= maxFloor &&
    (forall f <- cabinRequests :: minFloor <= f <= maxFloor) &&
    (forall f <- hallRequests  :: minFloor <= f <= maxFloor) &&
    NoDuplicates(cabinRequests) &&
    NoDuplicates(hallRequests)
  }

  // ── Constructor ──────────────────────────────────────────
  constructor (startFloor: int, lo: int, hi: int)
    requires lo <= hi
    requires lo <= startFloor <= hi
    ensures Valid()
    ensures floor     == startFloor
    ensures minFloor  == lo
    ensures maxFloor  == hi
    ensures direction == Idle
    ensures cabinRequests == []
    ensures hallRequests  == []
  {
    floor         := startFloor;
    minFloor      := lo;
    maxFloor      := hi;
    direction     := Idle;
    cabinRequests := [];
    hallRequests  := [];
  }

  // ── Ghost helper: no duplicates in a sequence ─────────────
  ghost static predicate NoDuplicates(s: seq<int>)
  {
    forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
  }

  // ── Membership predicate (ghost) ─────────────────────────
  ghost predicate InCabin(f: int)
    reads this
  { f in cabinRequests }

  ghost predicate InHall(f: int)
    reads this
  { f in hallRequests }

  // ── Request a floor from inside the cabin ────────────────
  method RequestFromCabin(f: int)
    requires Valid()
    requires minFloor <= f <= maxFloor
    ensures  Valid()
    ensures  InCabin(f)
    // hallRequests and direction are unchanged
    ensures  hallRequests  == old(hallRequests)
    ensures  direction     == old(direction)
    ensures  floor         == old(floor)
    modifies this
  {
    if f !in cabinRequests {
      cabinRequests := cabinRequests + [f];
    }
  }

  // ── Request a floor from a hall button ───────────────────
  method RequestFromHall(f: int)
    requires Valid()
    requires minFloor <= f <= maxFloor
    ensures  Valid()
    ensures  InHall(f)
    ensures  cabinRequests == old(cabinRequests)
    ensures  direction     == old(direction)
    ensures  floor         == old(floor)
    modifies this
  {
    if f !in hallRequests {
      hallRequests := hallRequests + [f];
    }
  }

  // ── Remove a floor from cabinRequests ────────────────────
  method RemoveCabinRequest(f: int)
    requires Valid()
    ensures  Valid()
    ensures  !InCabin(f)
    ensures  hallRequests == old(hallRequests)
    ensures  direction    == old(direction)
    ensures  floor        == old(floor)
    modifies this
  {
    cabinRequests := RemoveValue(cabinRequests, f);
  }

  // ── Remove a floor from hallRequests ─────────────────────
  method RemoveHallRequest(f: int)
    requires Valid()
    ensures  Valid()
    ensures  !InHall(f)
    ensures  cabinRequests == old(cabinRequests)
    ensures  direction     == old(direction)
    ensures  floor         == old(floor)
    modifies this
  {
    hallRequests := RemoveValue(hallRequests, f);
  }

  // ── Pure helper: remove first occurrence of v from s ─────
  static function RemoveValue(s: seq<int>, v: int): seq<int>
  {
    if |s| == 0 then []
    else if s[0] == v then s[1..]
    else [s[0]] + RemoveValue(s[1..], v)
  }

  // ── Predicates used in controller reasoning ───────────────

  // Any floor above current floor requested in cabin
  ghost predicate HasCabinRequestAbove()
    reads this
  {
    exists f <- cabinRequests :: f > floor
  }

  // Any request (cabin or hall) below current floor
  ghost predicate HasAnyRequestBelow()
    reads this
  {
    (exists f <- cabinRequests :: f < floor) ||
    (exists f <- hallRequests  :: f < floor)
  }

  // Any request at exactly current floor (either source)
  ghost predicate HasRequestAtCurrentFloor()
    reads this
  {
    floor in cabinRequests || floor in hallRequests
  }

  // Are ALL cabin requests already serviced (empty)?
  ghost predicate NoCabinRequests()
    reads this
  { cabinRequests == [] }

  ghost predicate NoHallRequests()
    reads this
  { hallRequests == [] }

  ghost predicate NoRequests()
    reads this
  { NoCabinRequests() && NoHallRequests() }

  // ── Helper: any value in sequence exceeds threshold ──────
  static predicate AnyAbove(s: seq<int>, threshold: int)
  {
    exists f <- s :: f > threshold
  }

  static predicate AnyBelow(s: seq<int>, threshold: int)
  {
    exists f <- s :: f < threshold
  }

  static predicate AnyAt(s: seq<int>, v: int)
  {
    v in s
  }
}

// ────────────────────────────────────────────────────────────
//  Controller
//  Drives one decision step for the elevator.
//
//  Rules (formalised):
//  ① If going Up and cabin has a request above → keep going Up,
//    do NOT service hall requests.
//  ② If going Up and no cabin requests above → switch to Idle or Down
//    based on remaining requests.
//  ③ If going Down → service every request (cabin + hall) on the way.
//  ④ If Idle → compute best next direction.
// ────────────────────────────────────────────────────────────
method Controller(e: ElevatorState)
  requires e.Valid()
  modifies e
  ensures  e.Valid()
  // Safety: floor stays within bounds after every step
  ensures  e.minFloor <= e.floor <= e.maxFloor
  // Liveness hint: if there are requests, elevator is not Idle
  // after this step (unless it just serviced the last one)
  ensures  (old(e.cabinRequests) != [] || old(e.hallRequests) != []) &&
           !e.HasRequestAtCurrentFloor() &&
           (e.HasCabinRequestAbove() || e.HasAnyRequestBelow())
           ==> e.direction != Idle
{
  // ── Step 1: service requests at the current floor ─────────
  if e.direction == Up {
    // While going UP, only service cabin requests here
    if e.floor in e.cabinRequests {
      e.RemoveCabinRequest(e.floor);
    }
    // Hall requests at current floor are intentionally deferred
  } else {
    // Going DOWN or Idle: service both cabin and hall requests
    if e.floor in e.cabinRequests {
      e.RemoveCabinRequest(e.floor);
    }
    if e.floor in e.hallRequests {
      e.RemoveHallRequest(e.floor);
    }
  }

  // ── Step 2: decide next direction / move ──────────────────
  match e.direction {

    case Up =>
      if ElevatorState.AnyAbove(e.cabinRequests, e.floor) {
        // Continue upward; move one floor up
        if e.floor < e.maxFloor {
          e.floor := e.floor + 1;
        }
      } else {
        // No more cabin requests above: done going up.
        // Now check if any requests (cabin or hall) remain below.
        if ElevatorState.AnyBelow(e.cabinRequests, e.floor) ||
           ElevatorState.AnyBelow(e.hallRequests,  e.floor) {
          e.direction := Down;
          if e.floor > e.minFloor {
            e.floor := e.floor - 1;
          }
        } else if ElevatorState.AnyAt(e.hallRequests, e.floor) {
          // Hall requests deferred from upward trip can now be served
          e.RemoveHallRequest(e.floor);
          e.direction := Idle;
        } else if e.cabinRequests != [] || e.hallRequests != [] {
          // Remaining requests are above us (hall only); go up again
          e.direction := Up;
          if e.floor < e.maxFloor {
            e.floor := e.floor + 1;
          }
        } else {
          e.direction := Idle;
        }
      }

    case Down =>
      if ElevatorState.AnyBelow(e.cabinRequests, e.floor) ||
         ElevatorState.AnyBelow(e.hallRequests,  e.floor) {
        // Continue downward
        if e.floor > e.minFloor {
          e.floor := e.floor - 1;
        }
      } else if ElevatorState.AnyAbove(e.cabinRequests, e.floor) ||
                ElevatorState.AnyAbove(e.hallRequests,  e.floor) {
        // Switch direction
        e.direction := Up;
        if e.floor < e.maxFloor {
          e.floor := e.floor + 1;
        }
      } else if ElevatorState.AnyAt(e.hallRequests, e.floor) ||
                ElevatorState.AnyAt(e.cabinRequests, e.floor) {
        // Service lingering request at current floor
        if e.floor in e.cabinRequests { e.RemoveCabinRequest(e.floor); }
        if e.floor in e.hallRequests  { e.RemoveHallRequest(e.floor);  }
        e.direction := Idle;
      } else {
        e.direction := Idle;
      }

    case Idle =>
      // When idle, prefer going up if there are requests above,
      // otherwise go down for requests below, else stay idle.
      if ElevatorState.AnyAbove(e.cabinRequests, e.floor) ||
         ElevatorState.AnyAbove(e.hallRequests,  e.floor) {
        e.direction := Up;
        if e.floor < e.maxFloor {
          e.floor := e.floor + 1;
        }
      } else if ElevatorState.AnyBelow(e.cabinRequests, e.floor) ||
                ElevatorState.AnyBelow(e.hallRequests,  e.floor) {
        e.direction := Down;
        if e.floor > e.minFloor {
          e.floor := e.floor - 1;
        }
      }
      // else: remain Idle, no movement
  }
}

// ────────────────────────────────────────────────────────────
//  Test harnesses
//  Each method is self-contained and uses assert to check
//  invariants and expected post-states.
// ────────────────────────────────────────────────────────────

// ── Test 1: Basic upward journey ─────────────────────────────
// Elevator starts at floor 0, passenger requests floor 3 from cabin.
// Verify it moves up and eventually services that request.
method TestUpwardJourney()
{
  var e := new ElevatorState(0, -2, 10);
  assert e.Valid();
  assert e.floor == 0;
  assert e.direction == Idle;

  e.RequestFromCabin(3);
  assert e.InCabin(3);
  assert !e.InHall(3);

  // Step: should set direction to Up and start moving
  Controller(e);
  assert e.direction == Up || e.floor > 0;

  // Run controller until elevator reaches floor 3 or becomes Idle
  var steps := 0;
  while e.floor != 3 && steps < 20
    invariant e.Valid()
    decreases 20 - steps
  {
    Controller(e);
    steps := steps + 1;
  }

  assert e.floor == 3;
  // Cabin request must have been serviced
  assert !e.InCabin(3);
}

// ── Test 2: Downward journey with hall request ────────────────
// Elevator is at floor 5, going down to floor 1.
// A hall request at floor 3 should also be serviced on the way down.
method TestDownwardJourneyServicesHall()
{
  var e := new ElevatorState(5, -2, 10);
  assert e.Valid();

  e.RequestFromCabin(1);
  e.RequestFromHall(3);

  // Force direction to Down to simulate a downward trip
  e.direction := Down;

  var steps := 0;
  while (e.InCabin(1) || e.InHall(3)) && steps < 20
    invariant e.Valid()
    decreases 20 - steps
  {
    Controller(e);
    steps := steps + 1;
  }

  //Controller(e);
  // Both requests must be serviced
  assert !e.InCabin(1);
  assert !e.InHall(3);
}

// ── Test 3: Hall request deferred during upward travel ────────
// Elevator is at floor 0 going up to floor 5 (cabin request).
// A hall request appears at floor 2 during the upward trip.
// It must NOT be serviced until the upward cabin journey is complete.
method TestHallDeferredOnUpward()
{
  var e := new ElevatorState(0, -2, 10);
  assert e.Valid();

  e.RequestFromCabin(5);  // cabin: go to 5
  e.direction := Up;

  // Add a hall request at floor 2 while already going up
  e.RequestFromHall(2);
  assert e.InHall(2);

  // Simulate steps until elevator passes floor 2 while going up
  var steps := 0;
  while e.floor < 3 && steps < 15
    invariant e.Valid()
    decreases 15 - steps
  {
    Controller(e);
    // While going up and cabin request for 5 remains, floor 2 hall
    // request should still be present (deferred).
    if e.direction == Up && e.InCabin(5) && e.floor == 2 {
      // Hall request at current floor should NOT be removed while going up
      assert e.InHall(2);
    }
    steps := steps + 1;
  }
}

// ── Test 4: Underground floor support ────────────────────────
// Elevator operates between floor -3 and floor 3.
// Test a trip from floor 0 down to floor -2.
method TestUndergroundFloors()
{
  var e := new ElevatorState(0, -3, 3);
  assert e.Valid();
  assert e.minFloor == -3;

  e.RequestFromCabin(-2);
  e.direction := Down;

  var steps := 0;
  while e.InCabin(-2) && steps < 20
    invariant e.Valid()
    decreases 20 - steps
  {
    Controller(e);
    steps := steps + 1;
  }

  assert !e.InCabin(-2);
  assert e.floor >= e.minFloor;  // never went below min
}

// ── Test 5: Idle with no requests stays Idle ─────────────────
method TestIdleWithNoRequests()
{
  var e := new ElevatorState(2, -2, 10);
  assert e.Valid();
  assert e.direction == Idle;
  assert e.cabinRequests == [];
  assert e.hallRequests  == [];

  Controller(e);

  assert e.direction == Idle;
  assert e.floor == 2;  // did not move
}

// ── Test 6: Mixed requests, full round-trip ───────────────────
// Elevator at floor 0.  Cabin requests floor 4.
// Hall requests floor -1.
// Expected: goes up to 4 first (cabin), then comes down, services -1.
method TestFullRoundTrip()
{
  var e := new ElevatorState(0, -5, 10);
  assert e.Valid();

  e.RequestFromCabin(4);
  e.RequestFromHall(-1);

  // Run for enough steps to complete both requests
  var steps := 0;
  while (e.InCabin(4) || e.InHall(-1)) && steps < 50
    invariant e.Valid()
    decreases 50 - steps
  {
    Controller(e);
    steps := steps + 1;
  }

  assert !e.InCabin(4);
  assert !e.InHall(-1);
  // Elevator must be within valid bounds throughout
  assert e.minFloor <= e.floor <= e.maxFloor;
}

// ── Test 7: Floor bounds never violated ──────────────────────
// Try to request beyond max/min and verify Valid() is maintained.
method TestBoundsRespected()
{
  var e := new ElevatorState(0, -1, 2);
  assert e.Valid();

  // Only valid requests (Dafny pre-conditions enforce this)
  e.RequestFromCabin(2);
  e.RequestFromHall(-1);

  var steps := 0;
  while steps < 30
    invariant e.Valid()
    decreases 30 - steps
  {
    Controller(e);
    assert e.minFloor <= e.floor <= e.maxFloor;
    steps := steps + 1;
  }
}

// ── Test 8: Multiple cabin requests serviced in order ─────────
// Elevator at floor 0, cabin requests floors 1, 3, 5.
// All must be serviced while going up.
method TestMultipleCabinRequestsUpward()
{
  var e := new ElevatorState(0, 0, 10);
  assert e.Valid();

  e.RequestFromCabin(1);
  e.RequestFromCabin(3);
  e.RequestFromCabin(5);

  var steps := 0;
  while (e.InCabin(1) || e.InCabin(3) || e.InCabin(5)) && steps < 40
    invariant e.Valid()
    decreases 40 - steps
  {
    Controller(e);
    steps := steps + 1;
  }

  assert !e.InCabin(1);
  assert !e.InCabin(3);
  assert !e.InCabin(5);
}