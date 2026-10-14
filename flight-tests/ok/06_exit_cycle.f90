! EXPECT: prints 8 (1 + 3 + 4, skipping 2, stopping after 4)
program t06
  implicit none
  integer :: i, s

  s = 0
  do i = 1, 10, 1
    if (i == 2) then
      cycle
    else
      s = s + i
    end if
    if (i == 4) then
      exit
    else
      s = s + 0
    end if
  end do
  write(*, *) s
end program t06
