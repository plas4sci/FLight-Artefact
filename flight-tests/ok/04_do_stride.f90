! EXPECT: prints 15, then 22 (1+4+7+10)
program t04
  implicit none
  integer :: i, s

  s = 0
  do i = 1, 5, 1
    s = s + i
  end do
  write(*, *) s

  s = 0
  do i = 1, 10, 3
    s = s + i
  end do
  write(*, *) s
end program t04
