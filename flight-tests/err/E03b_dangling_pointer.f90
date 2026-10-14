! EXPECT: ErrUseAfterFree (p points to memory that was deallocated)
program e03b
  implicit none
  integer, allocatable, target :: x
  integer, pointer :: p

  allocate(x)
  x = 1
  p => x
  deallocate(x)
  write(*, *) p
end program e03b
