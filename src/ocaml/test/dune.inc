(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/res_missing.expected res_missing.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to res_missing.output
     (with-stderr-to res_missing.output
      (run flight check cases/res_missing.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/different_names.expected different_names.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to different_names.output
     (with-stderr-to different_names.output
      (run flight check cases/different_names.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/result_redeclared.expected result_redeclared.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to result_redeclared.output
     (with-stderr-to result_redeclared.output
      (run flight check cases/result_redeclared.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/result_is_arg.expected result_is_arg.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to result_is_arg.output
     (with-stderr-to result_is_arg.output
      (run flight check cases/result_is_arg.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/redef_subunit.expected redef_subunit.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to redef_subunit.output
     (with-stderr-to redef_subunit.output
      (run flight check cases/redef_subunit.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/result_redeclared_arr.expected result_redeclared_arr.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to result_redeclared_arr.output
     (with-stderr-to result_redeclared_arr.output
      (run flight check cases/result_redeclared_arr.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/res_param.expected res_param.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to res_param.output
     (with-stderr-to res_param.output
      (run flight check cases/res_param.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/res_alloc.expected res_alloc.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to res_alloc.output
     (with-stderr-to res_alloc.output
      (run flight check cases/res_alloc.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/res_target.expected res_target.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to res_target.output
     (with-stderr-to res_target.output
      (run flight check cases/res_target.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/undefined_parameter.expected undefined_parameter.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to undefined_parameter.output
     (with-stderr-to undefined_parameter.output
      (run flight check cases/undefined_parameter.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/mixed_shape.expected mixed_shape.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to mixed_shape.output
     (with-stderr-to mixed_shape.output
      (run flight check cases/mixed_shape.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/shape_double_def.expected shape_double_def.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to shape_double_def.output
     (with-stderr-to shape_double_def.output
      (run flight check cases/shape_double_def.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/attrs_compat.expected attrs_compat.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to attrs_compat.output
     (with-stderr-to attrs_compat.output
      (run flight check cases/attrs_compat.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/arg_decl_missing.expected arg_decl_missing.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to arg_decl_missing.output
     (with-stderr-to arg_decl_missing.output
      (run flight check cases/arg_decl_missing.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/non_unique_args.expected non_unique_args.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to non_unique_args.output
     (with-stderr-to non_unique_args.output
      (run flight check cases/non_unique_args.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/implicit_none_missing.expected implicit_none_missing.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to implicit_none_missing.output
     (with-stderr-to implicit_none_missing.output
      (run flight check cases/implicit_none_missing.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/parse_declarations.expected parse_declarations.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to parse_declarations.output
     (with-stderr-to parse_declarations.output
      (run flight check cases/parse_declarations.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/valid_sub_unchanged.expected valid_sub_unchanged.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to valid_sub_unchanged.output
     (with-stderr-to valid_sub_unchanged.output
      (run flight check cases/valid_sub_unchanged.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/param_init.expected param_init.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to param_init.output
     (with-stderr-to param_init.output
      (run flight check cases/param_init.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/res_pointer.expected res_pointer.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to res_pointer.output
     (with-stderr-to res_pointer.output
      (run flight check cases/res_pointer.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/missing_intent.expected missing_intent.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to missing_intent.output
     (with-stderr-to missing_intent.output
      (run flight check cases/missing_intent.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/fun_defs.expected fun_defs.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to fun_defs.output
     (with-stderr-to fun_defs.output
      (run flight check cases/fun_defs.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/same_attribute.expected same_attribute.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to same_attribute.output
     (with-stderr-to same_attribute.output
      (run flight check cases/same_attribute.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/var_shadows_subunit.expected var_shadows_subunit.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to var_shadows_subunit.output
     (with-stderr-to var_shadows_subunit.output
      (run flight check cases/var_shadows_subunit.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/arg_param.expected arg_param.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to arg_param.output
     (with-stderr-to arg_param.output
      (run flight check cases/arg_param.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/result_is_arg_explicit.expected result_is_arg_explicit.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to result_is_arg_explicit.output
     (with-stderr-to result_is_arg_explicit.output
      (run flight check cases/result_is_arg_explicit.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/declarations.expected declarations.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to declarations.output
     (with-stderr-to declarations.output
      (run flight check cases/declarations.f90))))))

(rule
 (alias runtest)
 (package flight)
 (action
  (diff cases/redef_error_local.expected redef_error_local.output)))

(rule
 (alias runtest)
 (package flight)
 (action
  (progn
    (with-stdout-to redef_error_local.output
     (with-stderr-to redef_error_local.output
      (run flight check cases/redef_error_local.f90))))))

