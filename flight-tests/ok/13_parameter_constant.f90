! EXPECT: prints 10
program t13
  implicit none
  integer, parameter :: n = 5
  integer :: x

  x = n + n
  write(*, *) x
end program t13
