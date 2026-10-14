! EXPECT: prints 42
program t15
  implicit none
  integer :: r

  r = double(21)
  write(*, *) r

contains

  integer function double(x)
    integer, intent(in) :: x
    double = x * 2
  end function double
end program t15
