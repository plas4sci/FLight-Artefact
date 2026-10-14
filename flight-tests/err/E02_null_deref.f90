! EXPECT: ErrNullDeref (p never associated; could also surface as ErrUninitialised
!         depending on how the semantics initialises pointers)
program e02
  implicit none
  integer, pointer :: p

  write(*, *) p
end program e02
