! EXPECT: prints 5, then 6 (write through p is visible in x, and vice versa)
program t12
  implicit none
  integer, target :: x
  integer, pointer :: p

  x = 1
  p => x
  p = 5
  write(*, *) x
  x = 6
  write(*, *) p
end program t12
