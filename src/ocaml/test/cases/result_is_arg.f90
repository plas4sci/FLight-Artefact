program result_is_arg
    implicit none

contains
    integer function f(f)
        integer, intent(in) :: f
        f = 1
    end function f
end program result_is_arg