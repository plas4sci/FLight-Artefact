! EXPECT: prints 14, then 20, then -5
program t02
  implicit none
  integer :: x, y, z

  x = 2 + 3 * 4
  y = (2 + 3) * 4
  z = -(2 + 3)
  write(*, *) x
  write(*, *) y
  write(*, *) z
end program t02
