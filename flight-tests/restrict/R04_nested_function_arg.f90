! EXPECT: FlightRestriction NestedFunctionCall
program r04
  implicit none
  integer :: x

  x = id(id(2))

contains

  integer function id(y)
    integer, intent(in) :: y
    id = y
  end function id
end program r04
