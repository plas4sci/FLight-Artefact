! EXPECT: prints 10, then 30, then 99
program t08
  implicit none
  integer :: a(3)

  a = [10, 20, 30]
  write(*, *) a(1)
  write(*, *) a(3)
  a(2) = 99
  write(*, *) a(2)
end program t08
