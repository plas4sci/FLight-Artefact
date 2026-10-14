program result_is_arg_explicit
    implicit none

contains
    function f(f)
        integer, intent(in) :: f
    end function f
end program result_is_arg_explicit