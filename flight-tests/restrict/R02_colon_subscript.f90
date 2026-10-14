! EXPECT: FlightRestriction SubscriptColon
program r02
  implicit none
  integer :: a(3)
  integer :: x

  a = [1, 2, 3]
  x = a(:)
end program r02
