! EXPECT: prints 9 (3 x 3 iterations)
program t07
  implicit none
  integer :: i, j, c

  c = 0
  do i = 1, 3, 1
    do j = 1, 3, 1
      c = c + 1
    end do
  end do
  write(*, *) c
end program t07
