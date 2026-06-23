datatype Cell = Cell(open: bool, code: string)

class Postomat {
    var cells: array?<Cell>;
    ghost predicate Valid()
    reads this{
        cells != null
    }

    constructor (size: nat)
    requires size > 0
    ensures Valid(){
        var cellsArr := new Cell[size];
        forall i | 0 <= i < size {
            cellsArr[i] := Cell(false, "0000");
        }
        cells := cellsArr;
    }

    method OpenCell(id: nat, code: string) returns (success: bool)
        modifies cells
        requires Valid()
        requires id < cells.Length
        ensures Valid()
        ensures forall i :: 0 <= i < cells.Length && i != id ==> cells[i] == old(cells[i])  
        ensures success ==> 
              old(cells[id].open) == false && 
              old(cells[id].code) == code &&
              cells[id] == old(cells[id]).(open := true)
        ensures !success ==> cells[id] == old(cells[id])
    {
        if !cells[id].open && cells[id].code == code {
            var updatedCell := Cell(
                true,
                cells[id].code
            );
            cells[id] := updatedCell;
            success := true;
        } else {
            success := false;
        }
    }
}