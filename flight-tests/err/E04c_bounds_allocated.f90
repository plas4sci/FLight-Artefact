! EXPECT: ErrBounds (bounds are 2:4, so index 1 is out of range)
program e04c
  implicit none
  integer, allocatable :: a(:)

  allocate(a(2:4))
  a(2) = 1
  a(1) = 0
end program e04c
