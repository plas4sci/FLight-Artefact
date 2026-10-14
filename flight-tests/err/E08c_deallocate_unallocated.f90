! EXPECT: ErrAllocState
program e08c
  implicit none
  integer, allocatable :: a(:)

  deallocate(a)
end program e08c
