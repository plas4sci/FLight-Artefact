! EXPECT: FlightRestriction NestedArrayExpr
program r05
  implicit none
  integer :: a(2)

  a = [1, 2] 
  a = [[1, 2], 3]
end program r05
