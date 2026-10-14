program result_redeclared
    implicit none

contains
    integer function g(x)
        integer, intent(in) :: x
        integer :: g
        g = x
    end function g
end program result_redeclared