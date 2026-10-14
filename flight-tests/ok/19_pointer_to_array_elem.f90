! EXPECT: prints 50
program t19
  implicit none
  integer, target :: a(2)
  integer, pointer :: p(:)

  a = [1, 2]
  p => a
  p(2) = 50
  write(*, *) a(2)
end program t19
