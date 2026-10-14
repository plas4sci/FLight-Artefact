program res_param
    implicit none

contains
    function p(x)
        integer, intent(in) :: x
        integer, parameter :: p(3) = [1, 2, 3]
    end function p
end program res_param