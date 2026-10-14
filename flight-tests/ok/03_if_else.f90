! EXPECT: prints 1, then 2
program t03
  implicit none
  integer :: x, y

  x = 5
  if (x > 3) then
    y = 1
  else
    y = 2
  end if
  write(*, *) y

  if (x == 4) then
    y = 1
  else
    y = 2
  end if
  write(*, *) y
end program t03
