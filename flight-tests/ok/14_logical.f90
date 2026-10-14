! EXPECT: prints F (or .false.), then T
program t14
  implicit none
  logical :: b, c

  b = .not. (1 < 2)
  c = (1 < 2) .and. (3 > 2)
  write(*, *) b
  write(*, *) c
end program t14
