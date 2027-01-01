module

public import CoreLean.WilsonLoop.Proof.CommonFlatTerm

/-!
# Deprecated names of `Proof/CommonFlatTerm.lean`

The term of [WL] `lem:background-averages` which serves all later flat fields is not in general the
term from which a given later term is made, so it is named `IsCommonFlatTerm`.
Dot notation on a hypothesis with the old name finds the lemmas of `IsCommonFlatTerm`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open ParameterConstants.ChainRunSetting

namespace ParameterConstants.ChainRunSetting

@[deprecated (since := "2027-01-01")] alias IsCommonFlatParent := IsCommonFlatTerm
@[deprecated (since := "2027-01-01")] alias exists_isCommonFlatParent := exists_isCommonFlatTerm

end ParameterConstants.ChainRunSetting

namespace PreCouplingConstants

@[deprecated (since := "2027-01-01")] alias eventually_exists_isCommonFlatParent :=
  eventually_exists_isCommonFlatTerm
@[deprecated (since := "2027-01-01")] alias eventually_exists_common_flat_parent :=
  eventually_exists_common_flat_term

end PreCouplingConstants

end CoreLean.WilsonLoop
