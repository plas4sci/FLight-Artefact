program fun_defs
    implicit none
    integer :: r

    r = twice(2)

contains
    integer function twice(x)
        integer, intent(in) :: x
        twice = x * 2
    end function twice

    function triple(x)
        integer, intent(in) :: x
        integer :: triple
        triple = x * 3
    end function triple

    function pair(x)
        integer, intent(in) :: x
        integer, dimension(2) :: pair
        pair = [x, x]
    end function pair

    function triple_arr(x)
        integer, intent(in) :: x
        integer :: triple_arr(3)
        triple_arr = [x, x, x]
    end function triple_arr

    real function no_args()
        no_args = 1.0
    end function no_args
end program fun_defs