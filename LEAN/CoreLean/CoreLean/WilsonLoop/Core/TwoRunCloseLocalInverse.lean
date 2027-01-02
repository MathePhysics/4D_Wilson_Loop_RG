module

public import CoreLean.GridClose1
public import CoreLean.WilsonLoop.Core.CubeBlockCentres
public import CoreLean.WilsonLoop.Core.LocalInverseStability
public import CoreLean.WilsonLoop.Core.LocalisedMean
public import CoreLean.WilsonLoop.Core.TwoRunCloseProducts
public import CoreLean.WilsonLoop.Core.TwoRunRowMap

/-!
# The local inverses of close families of two runs

The local operators `F_□ = 1_□(Σ_{ι ∈ I_□} 𝒜_ι)1_□` of the parametrix of two runs are close if the
families `(𝒜_ι)` are, and so are their inverses `Γ_□` on the bonds of `□`.

## Main definitions

* `SeqDom.IsLocalShift.rowConj`: an operator on the data of run B, read in run A.

## Main statements

* `HasDefectBounds.blk_tsum_le`: the defect of the sum over the terms whose walks are linked to one
  walk.
* `HasDefectBounds.gamOf`: the inverses on a set of bonds of the sums of two close families are
  close.
* `hasWalkBounds_single`, `hasDefectBounds_single`: operators with block bounds, multiplied by the
  partition functions, are walk terms with the walks `((□, R_X))`.

## Implementation notes

* Both inverses are formed in run A (`gamOf_rowConj`), where the resolvent identity applies
  (`HasBlockBound.gamOf_sub`).
* The bounds of the local inverses are hypotheses, as in Core `lem:block-inverse-walks`(ii).

## References

* Supplement `lem:two-run-calculus`(ii), `def:two-run-families`.
* Core `lem:block-inverse-walks`(ii), `lem:parametrix-walks`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies WilsonLoop

variable {N : ℕ} [NeZero N]

/-! ### Operators of run B in run A -/

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} (hE : sh.E = Set.univ)

variable (sh) in
/-- **An operator on the data of run B, read in run A**: `Π T Π⁻¹` (Supplement
`def:two-run-families`). -/
def rowConj (T : (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ)) :
    (LBond A → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond A → Matrix (Fin N) (Fin N) ℂ) :=
  (sh.rowMapEquiv hE).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (sh.rowMapEquiv hE).symm.toContinuousLinearEquiv.toContinuousLinearMap)

variable {T : (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
  (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ)}

omit [NeZero N] in
@[simp]
theorem rowConj_rowMap (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
    sh.rowConj hE T (sh.rowMap hE f) = sh.rowMap hE (T f) := by
  change sh.rowMapEquiv hE (T ((sh.rowMapEquiv hE).symm (sh.rowMapEquiv hE f))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The sums of the block bounds agree in the two runs (Supplement `def:two-run-families`). -/
theorem sum_exp_dF_blk_rowMap (hRM : A.L ≤ A.R * A.L ^ A.mM) (δ : ℝ)
    {U : Config N (SequenceAverages.N0 A)} {U' : Config N (SequenceAverages.N0 sh.fine)}
    {y : Bp A} {z : Bp sh.fine} (hz : sh.fine.ef z.1 = A.ef y.1)
    (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
    ∑ y' : Bp A, Real.exp (-(δ * A.dF y.1 y'.1)) * (dataKind A).blk U (sh.rowMap hE f) y' =
      ∑ z' : Bp sh.fine, Real.exp (-(δ * sh.fine.dF z.1 z'.1)) *
        (dataKind sh.fine).blk U' f z' := by
  obtain ⟨e, he⟩ := exists_detEquiv hE
  refine Fintype.sum_equiv e _ _ fun y' ↦ ?_
  rw [blk_rowMap hE hRM (he y'), fine_dF_eq hE hz (he y')]

/-- **The block bounds of an operator of run B hold in run A** (Supplement `def:two-run-families`).
-/
theorem _root_.CoreLean.WalkFamilies.HasBlockBound.rowConj (hn : sh.IsTorusStep n)
    (hRM : A.L ≤ A.R * A.L ^ A.mM) {U : Config N (SequenceAverages.N0 A)}
    {U' : Config N (SequenceAverages.N0 sh.fine)} {b δ : ℝ} {p : ℤ}
    (h : HasBlockBound (dataKind sh.fine) (dataKind sh.fine) U' T Set.univ b p δ) :
    HasBlockBound (dataKind A) (dataKind A) U (sh.rowConj hE T) Set.univ b p δ := by
  rw [hasBlockBound_univ_iff dataKind_rest_univ] at h ⊢
  intro g y
  obtain ⟨f, rfl⟩ := (sh.rowMapEquiv hE).surjective g
  obtain ⟨e, he⟩ := exists_detEquiv hE
  rw [rowMapEquiv_apply, rowConj_rowMap, blk_rowMap hE hRM (he y) (U' := U'),
    sum_exp_dF_blk_rowMap hE hRM δ (he y) (U' := U'), hn.vectorBlockSpacing_eq,
    ← hn.vectorBlockSpacing_fine_eq (e y).1]
  exact h f (e y)

/-- **The inverse on the same bonds** of an operator of run B, read in run A (Supplement
`lem:two-run-calculus`(ii); Core `lem:block-inverse-walks`(ii)). -/
theorem gamOf_rowConj {S : Set (LBond A)} {S' : Set (LBond sh.fine)}
    (hS : ∀ c, sh.layerBond hE c ∈ S' ↔ c ∈ S)
    (hT : (restrBonds S').comp (T.comp (restrBonds S')) = T) :
    gamOf S (sh.rowConj hE T) = sh.rowConj hE (gamOf S' T) := by
  have hT' (v) : restrBonds S' (T (restrBonds S' v)) = T v := DFunLike.congr_fun hT v
  ext1 g
  obtain ⟨f, rfl⟩ := (sh.rowMapEquiv hE).surjective g
  refine (GridMaps.gamOf_transport (sh.rowMapEquiv hE).toLinearMap S' S T (sh.rowConj hE T)
    (rowMap_restrBonds hE hS) hT' (fun w ↦ ?_) (rowConj_rowMap hE) (fun w hw ↦ ?_)
    (fun u _ hu ↦ (sh.rowMapEquiv hE).map_eq_zero_iff.1 hu) f).trans
      (rowConj_rowMap hE (T := gamOf S' T) f).symm
  · obtain ⟨v, rfl⟩ := (sh.rowMapEquiv hE).surjective w
    rw [rowMapEquiv_apply, ← rowMap_restrBonds hE hS, rowConj_rowMap, ← rowMap_restrBonds hE hS,
      hT', rowConj_rowMap]
  · obtain ⟨v, rfl⟩ := (sh.rowMapEquiv hE).surjective w
    refine ⟨v, (sh.rowMapEquiv hE).injective ?_, rfl⟩
    exact (rowMap_restrBonds hE hS v).trans hw

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

open IsLocalShift

/-! ### Single walks -/

section Single

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
  {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {ω : RWalk hD RW}

/-- The sums of Core `eq:walk-expansion-term` are at most those of the block bounds, as `d ≤ d_ω`.
-/
theorem _root_.CoreLean.WalkFamilies.RWalk.kernelSum_le_sum {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ)
    {u : Bp S → ℝ} (hu : ∀ y, 0 ≤ u y) (y : Site (SequenceAverages.N0 S)) :
    ω.kernelSum δ k u y ≤ ∑ y' : Bp S, Real.exp (-(δ * S.dF y y'.1)) * u y' := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y' _ _ ↦
    mul_nonneg (Real.exp_pos _).le (hu y')).trans (Finset.sum_le_sum fun y' _ ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left (dF_le_dist ω y y'.1) hδ))) (hu y'))

/-- **The sums of the block bounds of data on one cube** are those of Core
`eq:walk-expansion-term` for the walk `((□, r))` (Core `lem:block-inverse-walks`(ii)): the walk has
`d_ω ≤ d` at the points of `□̃^{r+9}`. -/
theorem sum_exp_dF_blk_hMul_le (hRM : S.L ≤ S.R * S.L ^ S.mM) {q : Cube S hM hR} {r : ℕ}
    (hω : ω.cubes = [(q, r)]) {h : LBond S → ℝ} (hh : ∀ c, |h c| ≤ 1)
    (hsupp : ∀ c, cm c ∉ enl q 0 → h c = 0) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ)
    {U : Config N (SequenceAverages.N0 S)} (f : LBond S → Matrix (Fin N) (Fin N) ℂ)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ enl q (r + 9)) :
    ∑ y' : Bp S, Real.exp (-(δ * S.dF y y'.1)) * (dataKind S).blk U (hMul h f) y' ≤
      ω.kernelSum δ k ((dataKind S).blk U f) y := by
  classical
  have hzero (y' : Bp S) (hy' : y'.1 ∉ enl q 0) : (dataKind S).blk U (hMul h f) y' = 0 :=
    le_antisymm (dataKind_blk_le S U _ y' (fun c hc ↦ by
      have hcm : cm c = y'.1 := by rw [← hc]; exact (layerInitialCenter_val S hRM c).symm
      rw [hMul_apply, hsupp c (hcm ▸ hy')]
      simp) le_rfl) (dataKind_blk_nonneg S U _ y')
  rw [RWalk.kernelSum, (first_last_single_r hω).2]
  refine (Finset.sum_subset (Finset.subset_univ _) fun y' _ hy' ↦ ?_).symm.trans_le
    (Finset.sum_le_sum fun y' _ ↦ mul_le_mul (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (dist_single_le_r hω hy y'.1) hδ))) (blk_hMul_le f y' hh)
        (dataKind_blk_nonneg S U _ y') (Real.exp_pos _).le)
  rw [hzero y' fun h ↦ hy' (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    WalkFamilies.enl_mono q (Nat.zero_le _) h⟩), mul_zero]

/-- (W3) for a constant number on the walks `((□, r))` (Core `lem:block-inverse-walks`(ii)): at most
one of them has a given first cube. -/
theorem sum_const_le_of_single {r : ℕ} {ω₁ : DCube hD → RWalk hD RW}
    (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, r)]) {b : ℝ} (hb : 0 ≤ b) (q₀ : Cube S hM hR) (r₀ : ℕ)
    (s : Finset (DCube hD)) (hs : ∀ q ∈ s, (ω₁ q).first = (q₀, r₀)) : ∑ _q ∈ s, b ≤ b := by
  have hcard : s.card ≤ 1 := Finset.card_le_one.2 fun q hq q' hq' ↦ Subtype.ext (by
    have h₁ := hs q hq
    have h₂ := hs q' hq'
    rw [(first_last_single_r (hω₁ _)).1] at h₁ h₂
    exact (congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left hb (by exact_mod_cast hcard)

/-- The inverse on a set `T` of bonds, or `-(1 - 1_T)` if there is none, maps the data on `T` to
data on `T` (Core `lem:block-inverse-walks`(ii)). -/
theorem restrBonds_gamOf_apply {T : Set (LBond S)}
    {F : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hF : (restrBonds T).comp F = F) {f : LBond S → Matrix (Fin N) (Fin N) ℂ}
    (hf : restrBonds T f = f) : restrBonds T (gamOf T F f) = gamOf T F f := by
  have hc : compRestr (N := N) T f = 0 := by
    change f - restrBonds T f = 0
    rw [hf, sub_self]
  by_cases hu : IsUnit (F + compRestr T)
  · have hinv := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) f
    have hg : gamOf T F f = (Ring.inverse (F + compRestr T) :
        (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)) f := by
      rw [gamOf, sub_apply, hc, sub_zero]
    rw [mul_apply_eq_comp, ← hg] at hinv
    generalize gamOf T F f = g at hinv ⊢
    have hinv' : F g + (g - restrBonds T g) = f := hinv
    have hFg : restrBonds T (F g) = F g := DFunLike.congr_fun hF g
    have hidem : restrBonds T (restrBonds T g) = restrBonds T g :=
      DFunLike.congr_fun (restr_idem T) g
    have h₁ := congrArg (restrBonds T) hinv'
    rw [map_add, map_sub, hFg, hidem, sub_self, add_zero, hf] at h₁
    rw [h₁, add_eq_left, sub_eq_zero] at hinv'
    exact hinv'.symm
  · have h₀ : gamOf T F f = 0 := by
      rw [gamOf, sub_apply, hc, sub_zero, Ring.inverse_non_unit _ hu, zero_apply]
    rw [h₀, map_zero]

/-- **The local inverses as walk terms** (Core `lem:block-inverse-walks`(ii)): operators
`g_□Γ_□h̄_□` with the walks `((□, r))`, for multiplications by numbers in `[-1, 1]` and operators
`Γ_□` with block bounds which map the data `h̄_□f` to data on the bonds of `□`. -/
theorem hasWalkBounds_single (hRM : S.L ≤ S.R * S.L ^ S.mM) {r : ℕ} {ω₁ : DCube hD → RWalk hD RW}
    (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, r)]) {X : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    {g h : DCube hD → LBond S → ℝ} (hg : ∀ q c, |g q c| ≤ 1) (hh : ∀ q c, |h q c| ≤ 1)
    (hsupp : ∀ q c, cm c ∉ enl q.1 0 → h q c = 0) {b δ : ℝ} {p : ℤ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    {Γ : DCube hD → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : ∀ q, enl q.1 (r + 9) ⊆ X →
      HasBlockBound (dataKind S) (dataKind S) Φ.U (Γ q Φ) Set.univ b p δ)
    (hout : ∀ q, enl q.1 (r + 9) ⊆ X → ∀ f c, cm c ∉ enl q.1 0 → Γ q Φ (hMul (h q) f) c = 0) :
    HasWalkBounds (dataKind S) (dataKind S) X ω₁
      (fun q Ψ ↦ (hMul (g q)).comp ((Γ q Ψ).comp (hMul (h q)))) Φ p b δ fun _ ↦ b := by
  have hX {q : DCube hD} (hq : (ω₁ q).X ⊆ X) : enl q.1 (r + 9) ⊆ X := by
    rwa [X_single_r (hω₁ q)] at hq
  refine ⟨fun _ ↦ hb, sum_const_le_of_single hω₁ hb, fun q _ f ↦ ?_, fun q hq f y hy ↦ ?_,
    fun q hq f y hy ↦ ?_⟩
  · rw [(first_last_single_r (hω₁ q)).2]
    refine congrArg (fun v ↦ hMul (g q) (Γ q Φ v)) (funext fun c ↦ ?_)
    change hMul (h q) f c = hMul (h q) ((dataKind S).rest (enl q.1 (r + 4)) f) c
    rw [hMul_apply, hMul_apply]
    by_cases hc : cm c ∈ enl q.1 (r + 4)
    · exact congrArg (((h q c : ℝ) : ℂ) • ·) (ite_eq_left hc).symm
    · rw [hsupp q c fun h₀ ↦ hc (WalkFamilies.enl_mono q.1 (Nat.zero_le _) h₀)]
      simp
  · rw [(first_last_single_r (hω₁ q)).1] at hy
    refine le_antisymm (dataKind_blk_le S Φ.U _ y (fun c hc ↦ ?_) le_rfl)
      (dataKind_blk_nonneg S Φ.U _ y)
    have hcm : cm c = y.1 := by rw [← hc]; exact (layerInitialCenter_val S hRM c).symm
    have h₀ := hout q (hX hq) f c fun h₀ ↦
      hy (WalkFamilies.enl_mono q.1 (Nat.zero_le _) (hcm ▸ h₀))
    change ‖hMul (g q) (Γ q Φ (hMul (h q) f)) c‖ ≤ 0
    rw [hMul_apply, h₀, smul_zero, norm_zero]
  · rw [(first_last_single_r (hω₁ q)).1] at hy
    refine (blk_hMul_le _ y (hg q)).trans
      (((hasBlockBound_univ_iff dataKind_rest_univ).1 (hΓ q (hX hq)) _ y).trans ?_)
    exact mul_le_mul_of_nonneg_left (sum_exp_dF_blk_hMul_le hRM (hω₁ q) (hh q) (hsupp q) hδ 4 f
      (WalkFamilies.enl_mono q.1 (by omega) hy))
      (mul_nonneg hb (zpow_pos (vectorBlockSpacing_pos S y.1) p).le)

end Single

/-! ### The local inverses of two runs -/

section TwoRuns

variable {A : SeqDom} {sh : A.IsLocalShift} {n : ℕ} {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R}
  {ΩD : Set (Tor (ellT A.L A.mT))} {hD : GridDirichlet A hM hR ΩD}
  {hD' : GridDirichlet sh.fine hM hR ΩD} {RW : ℕ} {I J : Type} {ω : I → RWalk hD RW}
  {ω' : J → RWalk hD' RW}
  {K : I → Quad A N → (LBond A → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond A → Matrix (Fin N) (Fin N) ℂ)}
  {K' : J → Quad sh.fine N → (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ)}
  {Y : Set (Tor (ellT A.L A.mT))} {Φ : Quad A N} {Φ' : Quad sh.fine N} {p : ℤ} {B CΓ ε δ : ℝ}
  {e : I ≃ J} {d : I → ℝ} (hE : sh.E = Set.univ)

/-- **The defect of a part of an operator** (Supplement `lem:two-run-calculus`(ii), for the local
operators `F_□`): the sum over the terms whose walks are linked to one walk. -/
theorem HasDefectBounds.blk_tsum_le (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R) (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (h : HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y ω K
      ω' K' Φ Φ' p B ε δ e d) {ω₀ : RWalk hD RW} {s : Set I} {s' : Set J}
    (hs : ∀ ι, ι ∈ s ↔ e ι ∈ s')
    (hlink : ∀ ι ∈ s, ω₀.Linked (ω ι)) (hY : ∀ ι ∈ s, (ω' (e ι)).X ⊆ sh.fine.ef ⁻¹' Y)
    (hsum : Summable fun ι : s ↦ K ι Φ) (hsum' : Summable fun j : s' ↦ K' j Φ')
    (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) {y : Bp A} {z : Bp sh.fine}
    (hz : sh.fine.ef z.1 = A.ef y.1) :
    (dataKind A).blk Φ.U (sh.rowMap hE ((∑' j : s', K' j Φ') f) -
        (∑' ι : s, K ι Φ) (sh.rowMap hE f)) y ≤
      ε * (countN2 A.L RW * B) * vectorBlockSpacing A y.1 ^ p *
        ∑ z' : Bp sh.fine, Real.exp (-(δ * sh.fine.dF z.1 z'.1)) *
          (dataKind sh.fine).blk Φ'.U f z' := by
  have hu := dataKind_blk_nonneg sh.fine Φ'.U f
  have ha := (zpow_pos (vectorBlockSpacing_pos A y.1) p).le
  set k := ∑ z' : Bp sh.fine, Real.exp (-(δ * sh.fine.dF z.1 z'.1)) *
    (dataKind sh.fine).blk Φ'.U f z'
  have hk : 0 ≤ k := Finset.sum_nonneg fun z' _ ↦ mul_nonneg (Real.exp_pos _).le (hu z')
  have hker (ω₁ : RWalk hD' RW) :
      ω₁.kernelSum δ 5 ((dataKind sh.fine).blk Φ'.U f) z.1 ≤ k :=
    RWalk.kernelSum_le_sum hδ 5 hu z.1
  clear_value k
  have hb : HasFibreMajorant (fun ι ↦ (ω ι).key) d B :=
    (hasFibreMajorant_key_iff h.nonneg hB).2 h.majorant
  -- the defects are summable, with the defect of the sum as their sum
  have hA : HasSum (fun ι : s ↦ K ι Φ (sh.rowMap hE f)) ((∑' ι : s, K ι Φ) (sh.rowMap hE f)) :=
    hsum.hasSum.mapL (ContinuousLinearMap.apply ℂ _ (sh.rowMap hE f))
  have hB' : HasSum (fun ι : s ↦ sh.rowMap hE (K' (e ι) Φ' f))
      (sh.rowMap hE ((∑' j : s', K' j Φ') f)) := by
    have h₁ := ((hsum'.hasSum.mapL (ContinuousLinearMap.apply ℂ _ f)).mapL
      (sh.rowMapEquiv hE).toContinuousLinearEquiv.toContinuousLinearMap)
    exact (Equiv.hasSum_iff (e.subtypeEquiv hs)).2 h₁
  refine dataKind_blk_le A Φ.U _ y (fun c hc ↦ ?_) (by have := countN2_nonneg A.L RW; positivity)
  have hc' := Pi.hasSum.1 (hB'.sub hA) c
  refine le_of_tendsto hc'.norm (Filter.Eventually.of_forall fun t ↦ ?_)
  calc ‖∑ ι ∈ t, (sh.rowMap hE (K' (e ι) Φ' f) - K ι Φ (sh.rowMap hE f)) c‖
      ≤ ∑ ι ∈ t, ε * d ι * vectorBlockSpacing A y.1 ^ p * k := by
        refine norm_sum_le_of_le _ fun ι _ ↦ (le_dataKind_blk A Φ.U _ hc).trans ?_
        exact (h.blk_le hε (dataKind_blk_nonneg sh.fine) (hY ι ι.2) f hz).trans
          (mul_le_mul_of_nonneg_left (hker _)
            (mul_nonneg (mul_nonneg hε (h.nonneg _)) ha))
    _ = ε * (∑ ι ∈ t.map (Function.Embedding.subtype _), d ι) *
        vectorBlockSpacing A y.1 ^ p * k := by
        rw [Finset.sum_map, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        rfl
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hb.sum_le_of_mapsTo (keys := linkKeys ω₀) fun ι hι ↦ ?_).trans
            (mul_le_mul_of_nonneg_right (card_linkKeys_le hsep ω₀) hB)) hε) ha) hk
        obtain ⟨ι, -, rfl⟩ := Finset.mem_map.1 hι
        exact key_mem_linkKeys (hlink ι ι.2)

/-- **The local inverses of close families are close** (Supplement `lem:two-run-calculus`(ii); the
operators `Γ_□` of Core `lem:block-inverse-walks`(ii)): the inverses on the same bonds of
`1_S(Σ_ι K_ι)1_S`, for the sums over the terms whose walks are linked to one walk, if they have
block bounds. -/
theorem HasDefectBounds.gamOf (hn : sh.IsTorusStep n)
    (hsep : 27 * ((20 + 2 * RW) * A.L) ≤ A.R) (hδ : 0 < δ)
    (hr : A.toContSeq.r1 (1 / 4) δ ≤ ((A.R * A.L ^ A.mM : ℕ) : ℝ)) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hCΓ : 0 ≤ CΓ)
    (h : HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y ω K
      ω' K' Φ Φ' p B ε δ e d) {ω₀ : RWalk hD RW} {s : Set I} {s' : Set J}
    (hs : ∀ ι, ι ∈ s ↔ e ι ∈ s')
    (hlink : ∀ ι ∈ s, ω₀.Linked (ω ι)) (hY : ∀ ι ∈ s, (ω' (e ι)).X ⊆ sh.fine.ef ⁻¹' Y)
    (hsum : Summable fun ι : s ↦ K ι Φ) (hsum' : Summable fun j : s' ↦ K' j Φ')
    {S : Set (LBond A)} {S' : Set (LBond sh.fine)} (hS : ∀ c, sh.layerBond hE c ∈ S' ↔ c ∈ S)
    (hΓ : HasBlockBound (dataKind A) (dataKind A) Φ.U
      (WalkFamilies.gamOf S ((restrBonds S).comp ((∑' ι : s, K ι Φ).comp (restrBonds S)))) Set.univ
        CΓ (-p) δ)
    (hΓ' : HasBlockBound (dataKind sh.fine) (dataKind sh.fine) Φ'.U
      (WalkFamilies.gamOf S' ((restrBonds S').comp ((∑' j : s', K' j Φ').comp (restrBonds S'))))
        Set.univ CΓ (-p) δ) :
    HasBlockBound (dataKind A) (dataKind A) Φ.U
      ⇑(sh.rowConj hE (WalkFamilies.gamOf S' ((restrBonds S').comp ((∑' j : s', K' j Φ').comp
          (restrBonds S')))) -
        WalkFamilies.gamOf S ((restrBonds S).comp ((∑' ι : s, K ι Φ).comp (restrBonds S)))) Set.univ
      (2 * A.toContSeq.c1 (1 / 4) δ ^ 2 * CΓ ^ 2 * (ε * (countN2 A.L RW * B))) (-p) (δ / 2) := by
  have hRM := L_le_RM hR
  set FA := (restrBonds S).comp ((∑' ι : s, K ι Φ).comp (restrBonds S)) with hFA
  set FB := (restrBonds S').comp ((∑' j : s', K' j Φ').comp (restrBonds S')) with hFB
  have hlA : (restrBonds S).comp FA = FA := by
    rw [hFA, ← ContinuousLinearMap.comp_assoc, restr_idem]
  have hrA : FA.comp (restrBonds S) = FA := by
    rw [hFA, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, restr_idem]
  have hlB : (restrBonds S').comp FB = FB := by
    rw [hFB, ← ContinuousLinearMap.comp_assoc, restr_idem]
  have hrB : FB.comp (restrBonds S') = FB := by
    rw [hFB, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, restr_idem]
  have hl : (restrBonds S).comp (sh.rowConj hE FB) = sh.rowConj hE FB := by
    ext1 g
    obtain ⟨f, rfl⟩ := (sh.rowMapEquiv hE).surjective g
    rw [rowMapEquiv_apply, ContinuousLinearMap.comp_apply, rowConj_rowMap,
      ← rowMap_restrBonds hE hS]
    exact congrArg (sh.rowMap hE) (DFunLike.congr_fun hlB f)
  have hr' : (sh.rowConj hE FB).comp (restrBonds S) = sh.rowConj hE FB := by
    ext1 g
    obtain ⟨f, rfl⟩ := (sh.rowMapEquiv hE).surjective g
    rw [rowMapEquiv_apply, ContinuousLinearMap.comp_apply, ← rowMap_restrBonds hE hS,
      rowConj_rowMap, rowConj_rowMap]
    exact congrArg (sh.rowMap hE) (DFunLike.congr_fun hrB f)
  have hg : WalkFamilies.gamOf S (sh.rowConj hE FB) = sh.rowConj hE (WalkFamilies.gamOf S' FB) :=
    gamOf_rowConj hE hS (by rw [hrB, hlB])
  rw [← hg]
  refine HasBlockBound.gamOf_sub hlA hl hrA hr' hδ hr (SeqDom.sp_pos A.Lpos n)
    hn.vectorBlockSpacing_eq hCΓ (mul_nonneg hε (mul_nonneg (countN2_nonneg _ _) hB)) hΓ ?_ ?_
  · rw [hg]
    exact hΓ'.rowConj hE hn hRM
  -- the defect of the local operator
  rw [hasBlockBound_univ_iff dataKind_rest_univ]
  intro g y
  obtain ⟨f, rfl⟩ := (sh.rowMapEquiv hE).surjective g
  obtain ⟨e', he'⟩ := exists_detEquiv hE
  have hF : (sh.rowConj hE FB - FA) (sh.rowMapEquiv hE f) =
      restrBonds S (sh.rowMap hE ((∑' j : s', K' j Φ') (restrBonds S' f)) -
        (∑' ι : s, K ι Φ) (sh.rowMap hE (restrBonds S' f))) := by
    rw [sub_apply, rowMapEquiv_apply, rowConj_rowMap, map_sub, ← rowMap_restrBonds hE hS,
      rowMap_restrBonds hE hS f]
    rfl
  rw [hF, rowMapEquiv_apply, sum_exp_dF_blk_rowMap hE hRM δ (he' y) (U' := Φ'.U)]
  refine ((blk_restr_le _ _ _ y).trans_eq (one_mul _)).trans
    ((h.blk_tsum_le hE hsep hδ.le hB hε hs hlink hY hsum hsum' _ (he' y)).trans ?_)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z' _ ↦ mul_le_mul_of_nonneg_left
    ((blk_restr_le _ _ f z').trans_eq (one_mul _)) (Real.exp_pos _).le) ?_
  exact mul_nonneg (mul_nonneg hε (mul_nonneg (countN2_nonneg _ _) hB))
    (zpow_pos (vectorBlockSpacing_pos A y.1) p).le

/-- **The families of the local inverses are close** (Supplement `lem:two-run-calculus`(ii)): the
terms `g_□Γ_□h̄_□` with the walks `((□, r))`, if the multiplications of the two runs are by the
same numbers and the operators `Γ_□` of run B, read in run A, differ from those of run A by
operators with the block bound `εb`. -/
theorem hasDefectBounds_single (hRM : A.L ≤ A.R * A.L ^ A.mM) {eD : DCube hD ≃ DCube hD'}
    (heD : ∀ q, IsSameCube sh q.1 (eD q).1) {r : ℕ} {ω₁ : DCube hD → RWalk hD RW}
    {ω₁' : DCube hD' → RWalk hD' RW} (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, r)])
    (hω₁' : ∀ q, (ω₁' q).cubes = [(q.1, r)]) {g h : DCube hD → LBond A → ℝ}
    {g' h' : DCube hD' → LBond sh.fine → ℝ}
    (hg' : ∀ q c, g' (eD q) (sh.layerBond hE c) = g q c)
    (hh' : ∀ q c, h' (eD q) (sh.layerBond hE c) = h q c) (hg : ∀ q c, |g q c| ≤ 1)
    (hh : ∀ q c, |h' q c| ≤ 1) (hsupp : ∀ q c, cm c ∉ enl q.1 0 → h' q c = 0) {b : ℝ}
    (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {Γ : DCube hD → Quad A N → (LBond A → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond A → Matrix (Fin N) (Fin N) ℂ)}
    {Γ' : DCube hD' → Quad sh.fine N → (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond sh.fine → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : ∀ q, enl (eD q).1 (r + 9) ⊆ sh.fine.ef ⁻¹' Y → HasBlockBound (dataKind A) (dataKind A) Φ.U
      ⇑(sh.rowConj hE (Γ' (eD q) Φ') - Γ q Φ) Set.univ (ε * b) p δ)
    (hout : ∀ q, enl (eD q).1 (r + 9) ⊆ sh.fine.ef ⁻¹' Y → ∀ f c, cm c ∉ enl q.1 0 →
      (sh.rowConj hE (Γ' (eD q) Φ') - Γ q Φ) (hMul (h q) f) c = 0) :
    HasDefectBounds sh (dataKind sh.fine) (dataKind A) (sh.rowMap hE) (sh.rowMap hE) Y ω₁
      (fun q Ψ ↦ (hMul (g q)).comp ((Γ q Ψ).comp (hMul (h q)))) ω₁'
      (fun q Ψ ↦ (hMul (g' q)).comp ((Γ' q Ψ).comp (hMul (h' q)))) Φ Φ' p b ε δ eD fun _ ↦ b := by
  have hX {q : DCube hD} (hq : (ω₁' (eD q)).X ⊆ sh.fine.ef ⁻¹' Y) :
      enl (eD q).1 (r + 9) ⊆ sh.fine.ef ⁻¹' Y := by
    rwa [X_single_r (hω₁' _)] at hq
  have hdef (q : DCube hD) (f : LBond sh.fine → Matrix (Fin N) (Fin N) ℂ) :
      sh.rowMap hE (((hMul (g' (eD q))).comp ((Γ' (eD q) Φ').comp (hMul (h' (eD q))))) f) -
        ((hMul (g q)).comp ((Γ q Φ).comp (hMul (h q)))) (sh.rowMap hE f) =
      hMul (g q) ((sh.rowConj hE (Γ' (eD q) Φ') - Γ q Φ) (hMul (h q) (sh.rowMap hE f))) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rowMap_hMul hE (hg' q),
      sub_apply, map_sub, ← rowMap_hMul hE (hh' q), rowConj_rowMap]
  refine ⟨fun q ↦ ?_, fun _ ↦ hb, sum_const_le_of_single hω₁ hb, fun q _ f f' hf ↦ ?_,
    fun q hq f y hy ↦ ?_, fun q hq f y z hz hy ↦ ?_⟩
  · rw [IsSameWalk, hω₁, hω₁']
    exact .cons ⟨heD q, rfl⟩ .nil
  · rw [hdef, hdef, ← rowMap_hMul hE (hh' q), ← rowMap_hMul hE (hh' q)]
    refine congrArg (fun v ↦ hMul (g q) ((sh.rowConj hE (Γ' (eD q) Φ') - Γ q Φ) (sh.rowMap hE v)))
      (funext fun c ↦ ?_)
    rw [(first_last_single_r (hω₁' _)).2] at hf
    rw [hMul_apply, hMul_apply]
    by_cases hc : cm c ∈ enl (eD q).1 (r + 5)
    · have hfc := congrFun hf c
      simp only [dataKind] at hfc
      rw [ite_eq_left hc, ite_eq_left hc] at hfc
      rw [hfc]
    · rw [hsupp _ c fun h₀ ↦ hc (WalkFamilies.enl_mono _ (Nat.zero_le _) h₀)]
      simp
  · rw [(first_last_single_r (hω₁ q)).1] at hy
    rw [hdef]
    refine le_antisymm (dataKind_blk_le A Φ.U _ y (fun c hc ↦ ?_) le_rfl)
      (dataKind_blk_nonneg A Φ.U _ y)
    have hcm : cm c = y.1 := by rw [← hc]; exact (layerInitialCenter_val A hRM c).symm
    rw [hMul_apply, hout q (hX hq) _ c fun h₀ ↦
      hy (WalkFamilies.enl_mono q.1 (Nat.zero_le _) (hcm ▸ h₀)), smul_zero, norm_zero]
  · rw [(first_last_single_r (hω₁ q)).1] at hy
    rw [hdef]
    refine (blk_hMul_le _ y (hg q)).trans
      (((hasBlockBound_univ_iff dataKind_rest_univ).1 (hΓ q (hX hq)) _ y).trans ?_)
    rw [← rowMap_hMul hE (hh' q), sum_exp_dF_blk_rowMap hE hRM δ hz (U' := Φ'.U)]
    refine mul_le_mul_of_nonneg_left (sum_exp_dF_blk_hMul_le (S := sh.fine) hRM (hω₁' _) (hh _)
      (hsupp _) hδ 5 f ?_)
      (mul_nonneg (mul_nonneg hε hb) (zpow_pos (vectorBlockSpacing_pos A y.1) p).le)
    exact ((heD q).mem_enl_iff_of_ef_eq _ hz).2 (WalkFamilies.enl_mono q.1 (by omega) hy)

end TwoRuns

end WilsonLoop

end CoreLean
