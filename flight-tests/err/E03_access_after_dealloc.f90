! EXPECT: ErrNullDeref
program e03
  implicit none
  integer, allocatable :: a(:)

  allocate(a(1:3))
  a(1) = 1
  deallocate(a)
  write(*, *) a(1)
end program e03
