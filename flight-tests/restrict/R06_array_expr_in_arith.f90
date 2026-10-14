! EXPECT: FlightRestriction NestedArrayExpr
program r06
  implicit none
  integer :: x

  x = 1 + [1, 2]
end program r06
