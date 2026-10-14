! EXPECT: ErrAllocState
program e08
  implicit none
  integer, allocatable :: a(:)

  allocate(a(1:2))
  allocate(a(1:3))
end program e08
