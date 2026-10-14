! EXPECT: ErrAllocState
program e08b
  implicit none
  integer, allocatable :: a(:)

  allocate(a(1:2))
  deallocate(a)
  deallocate(a)
end program e08b
