! EXPECT: prints 0 (zero-trip loop), then 15 (counting down 5..1)
program t05
  implicit none
  integer :: i, s

  s = 0
  do i = 5, 1, 1
    s = s + i
  end do
  write(*, *) s

  do i = 5, 1, -1
    s = s + i
  end do
  write(*, *) s
end program t05
