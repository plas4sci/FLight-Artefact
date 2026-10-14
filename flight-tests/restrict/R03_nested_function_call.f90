! EXPECT: FlightRestriction NestedFunctionCall
program r03
  implicit none
  integer :: x

  x = 1 + id(2)

contains

  integer function id(y)
    integer, intent(in) :: y
    id = y
  end function id
end program r03
