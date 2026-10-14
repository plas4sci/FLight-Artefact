program result_redeclared_arr
    implicit none

contains
    integer function g(x)
        integer, intent(in) :: x
        integer :: g(10)
    end function g
end program result_redeclared_arr