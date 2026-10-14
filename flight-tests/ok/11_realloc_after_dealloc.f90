! EXPECT: prints 2 (allocate, free, allocate again is legal)
program t11
  implicit none
  integer, allocatable :: a(:)

  allocate(a(1:2))
  a(1) = 1
  deallocate(a)
  allocate(a(1:4))
  a(1) = 2
  write(*, *) a(1)
  deallocate(a)
end program t11
