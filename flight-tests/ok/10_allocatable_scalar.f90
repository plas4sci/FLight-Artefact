! EXPECT: prints 5
program t10
  implicit none
  integer, allocatable :: x

  allocate(x)
  x = 5
  write(*, *) x
  deallocate(x)
end program t10
