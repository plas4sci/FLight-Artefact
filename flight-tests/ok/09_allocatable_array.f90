! EXPECT: prints 7, then 9
program t09
  implicit none
  integer, allocatable :: a(:)

  allocate(a(1:3))
  a(1) = 7
  a(3) = 9
  write(*, *) a(1)
  write(*, *) a(3)
  deallocate(a)
end program t09
