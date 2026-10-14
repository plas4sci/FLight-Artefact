! EXPECT: FlightRestriction GlobalVar "g"
program r07
  implicit none
  integer :: g, r

  g = 1
  r = f(2)

contains

  integer function f(x)
    integer, intent(in) :: x
    f = x + g
  end function f
end program r07
