import CoreLean.RetainedWalkCubeFirstDifferences

/-! The cutoff product estimates in clause (iv) of the walk cube lemma. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages Transports SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "ScalarMat" => Matrix (Fin 1) (Fin 1) ℂ
local notation "scalar!" φ => (fun x : Fine => (φ x : ℂ) • (1 : ScalarMat))

private theorem walkCube_scalar_norm (r : ℝ) :
    ‖(r : ℂ) • (1 : ScalarMat)‖ = |r| := by
  rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem walkCube_scalar_hol (γ : List (Bond (SequenceAverages.N0 S))) :
    (RelativeAverage.oneC (N := 1)).hol γ = 1 :=
  SFBounds.hol_triv γ

/-- A modulus on pairs of length at most one spacing bounds the real cutoff seminorm. -/
private theorem walkCubeCutoffHolder_le {i : ℕ} {β C : ℝ} {φ : Fine → ℝ}
    (hC : 0 ≤ C) (hMod : ∀ x x', x ≠ x' → Blocks.d1 x x' ≤ S.L ^ i →
      |φ x' - φ x| ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ β * C) :
    walkCubeCutoffHolder i β φ ≤ C := by
  apply (holderNorm_le_iff hC).2
  intro _ x x' γ hne hd _
  rw [term_le_iff hne S.Lpos, walkCube_scalar_hol, Ad_one, ← sub_smul,
    ← Complex.ofReal_sub, walkCube_scalar_norm]
  exact hMod x x' hne hd

private theorem walkCube_scalar_sup (φ : Fine → ℝ) :
    ‖scalar! φ‖ = ‖φ‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_)
  · rw [walkCube_scalar_norm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ x
  · simpa only [walkCube_scalar_norm, Real.norm_eq_abs] using
      norm_le_pi_norm (scalar! φ) x

variable (S) in
set_option maxHeartbeats 600000 in
-- The norm on the translated cutoff elaborates through the dependent fine torus.
/-- The partition coefficient controls the scalar Hölder norm at the nearby scales. -/
theorem retained_walk_cube_cutoff_data
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (toScales S hM hR).Idx) {Ch : ℝ} (hCh : 1 ≤ Ch)
    (hLip : ∀ x x' : Fin 4 → ℝ,
      |(toDomainsDirichlet S hM hR hD).hpu q x - (toDomainsDirichlet S hM hR hD).hpu q x'|
        ≤ Ch * PartitionUnity.dT (toScales S hM hR).hℓ x x' / (toScales S hM hR).s q.1) :
    (∀ w : Fine, ‖fun z : Fine => hWDir S hM hR hD q (z + w)‖ ≤ 1) ∧
    ∀ i ≤ S.k, sp S.L S.k i ≤ S.L * sp S.L S.k q.1 →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 → ∀ w : Fine,
        walkCubeCutoffHolder i β (fun z => hWDir S hM hR hD q (z + w)) ≤ Ch := by
  refine ⟨?_, ?_⟩
  · intro w
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro x
    have h : 0 ≤ hWDir S hM hR hD q (x + w) ∧ hWDir S hM hR hD q (x + w) ≤ 1 :=
      (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S (x + w))
    change ‖hWDir S hM hR hD q (x + w)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  · intro i _ hi β _ hβ₁ w
    apply walkCubeCutoffHolder_le (zero_le_one.trans hCh)
    intro x x' hne hd
    have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hPow : (0 : ℝ) < (S.L : ℝ)^i := pow_pos hL i
    have hMpos : 1 ≤ S.mM := by
      by_contra! h
      have hh : S.mM = 0 := by omega
      simp [hh] at hM
    have hML : (S.L : ℝ) ≤ (S.L ^ S.mM : ℕ) := by
      exact_mod_cast (show S.L ≤ S.L ^ S.mM from by
        simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos hMpos)
    have hj0 : 0 ≤ sp S.L S.k q.1 := (Lattices.sp_pos S.Lpos _).le
    have hs : sp S.L S.k i ≤ (toScales S hM hR).s q.1 :=
      hi.trans (mul_le_mul_of_nonneg_right hML hj0)
    have hη : 0 < eta S.L S.k := eta_pos S.Lpos
    have hCh0 : 0 ≤ Ch := zero_le_one.trans hCh
    let r := (Blocks.d1 x x' : ℝ) / (S.L : ℝ)^i
    have hr : 0 < r := div_pos (by exact_mod_cast d1_pos hne) hPow
    have hr₁ : r ≤ 1 := (div_le_one hPow).mpr (by exact_mod_cast hd)
    have hrβ : r ≤ r^β := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr₁ hβ₁
    have hDist := hLip (WalkBridge.lift S (x' + w)) (WalkBridge.lift S (x + w))
    rw [dT_lift] at hDist
    have hxy : Blocks.dinf (x' + w) (x + w) ≤ Blocks.d1 x x' := by
      have h := Blocks.dinf_le_d1 (x' + w) (x + w)
      rwa [d1_add_add, Transports.d1_comm x' x] at h
    have hxy' : (Blocks.dinf (x' + w) (x + w) : ℝ) ≤ (Blocks.d1 x x' : ℕ) := by exact_mod_cast hxy
    calc
      _ ≤ Ch * ((Blocks.dinf (x' + w) (x + w) : ℝ) * eta S.L S.k) /
          (toScales S hM hR).s q.1 := hDist
      _ ≤ Ch * ((Blocks.d1 x x' : ℝ) * eta S.L S.k) /
          (toScales S hM hR).s q.1 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxy' hη.le) hCh0)
          ((toScales S hM hR).s_pos _).le
      _ ≤ Ch * ((Blocks.d1 x x' : ℝ) * eta S.L S.k) / sp S.L S.k i := by
        exact div_le_div_of_nonneg_left (by positivity) (Lattices.sp_pos S.Lpos i) hs
      _ = Ch * r := by
        dsimp only [r, sp]
        field_simp [(eta_pos (k := S.k) S.Lpos).ne']
      _ ≤ r^β * Ch := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hrβ hCh0

variable {N : ℕ}
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

private theorem walkCube_product_norm (φ : Fine → ℝ) (f : Scalars) :
    ‖hmulL φ f‖ ≤ ‖φ‖ * ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro x
  change ‖(φ x : ℂ) • f x‖ ≤ ‖φ‖ * ‖f‖
  rw [norm_smul, Complex.norm_real]
  exact mul_le_mul (norm_le_pi_norm φ x) (norm_le_pi_norm f x) (norm_nonneg _) (norm_nonneg _)

private theorem walkCube_holder_product (W : Cfg) {i : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (φ : Fine → ℝ) (f : Scalars) :
    holderNorm S.L i W β (fun (_ : Unit) => hmulL φ f) ≤
      ‖φ‖ * holderNorm S.L i W β (fun (_ : Unit) => f) + walkCubeCutoffHolder i β φ * ‖f‖ :=
  holderNorm_smul_le S.Lpos W hβ φ f (norm_nonneg _) holderNorm_nonneg (norm_nonneg _)
    (fun x => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm φ x)
    (walkCubeCutoffHolder_modulus i β φ) (fun x => norm_le_pi_norm f x)

private theorem walkCube_holder_product_family (W : Cfg) {ι : Type} [Fintype ι]
    {i : ℕ} {β : ℝ} (hβ : 0 ≤ β) (φ : Fine → ℝ) (f : ι → Scalars) :
    holderNorm S.L i W β (fun k => hmulL φ (f k)) ≤
      ‖φ‖ * holderNorm S.L i W β f + walkCubeCutoffHolder i β φ * ‖f‖ := by
  have hH : 0 ≤ holderNorm S.L i W β f := holderNorm_nonneg
  have hΦ : 0 ≤ walkCubeCutoffHolder i β φ := holderNorm_nonneg
  let B := ‖φ‖ * holderNorm S.L i W β f + walkCubeCutoffHolder i β φ * ‖f‖
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg (norm_nonneg _) hH) (mul_nonneg hΦ (norm_nonneg _))
  apply (holderNorm_le_iff hB).2
  intro k x x' γ hne hd hγ
  have hk : holderNorm S.L i W β (fun (_ : Unit) => f k) ≤ holderNorm S.L i W β f := by
    apply (holderNorm_le_iff hH).2
    intro _ z z' γ' hne' hd' hγ'
    exact le_holderNorm (U := W) (f := f) (β := β) k hne' hd' hγ'
  have hprod : holderNorm S.L i W β (fun (_ : Unit) => hmulL φ (f k)) ≤ B :=
    (walkCube_holder_product W hβ φ (f k)).trans <| add_le_add
      (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm f k) hΦ)
  exact ((holderNorm_le_iff hB).1 hprod) () x x' γ hne hd hγ

variable (S) in
set_option maxHeartbeats 600000 in
-- The final conjunction expands finite-family supremum and Hölder norms at both scales.
/-- The scalar cutoff, multiplication and transported input bounds in clause (iv). -/
theorem retained_walk_cube_products
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (toScales S hM hR).Idx) {Ch : ℝ} (hCh : 1 ≤ Ch)
    (hLip : ∀ x x' : Fin 4 → ℝ,
      |(toDomainsDirichlet S hM hR hD).hpu q x - (toDomainsDirichlet S hM hR hD).hpu q x'|
        ≤ Ch * PartitionUnity.dT (toScales S hM hR).hℓ x x' / (toScales S hM hR).s q.1)
    {U V : Cfg} {c_sf : ℝ} {y y' : Bp S}
    (hTransport : RetainedWalkCubeTransport U V q.1 (cubeC hM hR (q := q)) c_sf)
    (hy' : y'.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hScale : sp S.L S.k (S.toDomSeq.sc y.1) ≤ S.L * sp S.L S.k q.1)
    (hScale' : sp S.L S.k (S.toDomSeq.sc y'.1) ≤ S.L * sp S.L S.k q.1) :
    RetainedWalkCubeProducts U V q.1 (hWDir S hM hR hD q) Ch y y' := by
  let h := hWDir S hM hR hD q
  have hCh0 : 0 ≤ Ch := zero_le_one.trans hCh
  obtain ⟨hSup, hCut⟩ := retained_walk_cube_cutoff_data S hM hR hD q hCh hLip
  refine ⟨hCut, (by
    intro W _ i _ _ β hβ _ φ ι _ f
    exact walkCube_holder_product_family (i := i) W hβ φ f), ?_⟩
  intro β hβ hβ₁
  constructor
  · intro ζ w _
    let i := S.toDomSeq.sc y.1
    let hw : Fine → ℝ := fun z => h (z + w)
    have hscalar (x : Fine) : hmulL hw (scalar! ζ) x = (scalar! (fun z => ζ z * hw z)) x := by
      change (hw x : ℂ) • ((ζ x : ℂ) • (1 : ScalarMat)) =
        ((ζ x * hw x : ℝ) : ℂ) • (1 : ScalarMat)
      rw [smul_smul, Complex.ofReal_mul, mul_comm]
    have hcomp : hmulL hw (scalar! ζ) = scalar! (fun z => ζ z * hw z) := funext hscalar
    have hcut : walkCubeCutoffHolder i β (fun z => ζ z * hw z) ≤
        ‖hw‖ * walkCubeCutoffHolder i β ζ + walkCubeCutoffHolder i β hw * ‖ζ‖ := by
      have hh := walkCube_holder_product (i := i) (RelativeAverage.oneC (N := 1)) hβ hw (scalar! ζ)
      rw [hcomp, walkCube_scalar_sup] at hh
      exact hh
    have hsup : ‖fun z => ζ z * hw z‖ ≤ ‖hw‖ * ‖ζ‖ := by
      have hh := walkCube_product_norm hw (scalar! ζ)
      rwa [hcomp, walkCube_scalar_sup, walkCube_scalar_sup] at hh
    have hholder := hCut i (S.toDomSeq.sc_le _) hScale β hβ hβ₁ w
    have hζ0 : 0 ≤ walkCubeCutoffHolder i β ζ := holderNorm_nonneg
    have hh1 : ‖hw‖ ≤ 1 := hSup w
    have h₁ := mul_le_mul_of_nonneg_right hh1 hζ0
    have h₂ := mul_le_mul_of_nonneg_right hh1 (norm_nonneg ζ)
    have h₃ := mul_le_mul_of_nonneg_right hholder (norm_nonneg ζ)
    change walkCubeCutoffHolder i β (fun z => ζ z * hw z) + ‖fun z => ζ z * hw z‖ ≤
      (1 + Ch) * (walkCubeCutoffHolder i β ζ + ‖ζ‖)
    linarith only [hcut, hsup, h₁, h₂, h₃, mul_nonneg hCh0 hζ0]
  · intro ι _ f hf
    let i := S.toDomSeq.sc y'.1
    let H := holderNorm S.L i U β f
    have hH0 : 0 ≤ H := holderNorm_nonneg
    have hsup : ‖h‖ ≤ 1 := by simpa only [add_zero] using hSup 0
    have hholder : walkCubeCutoffHolder i β h ≤ Ch := by
      simpa only [add_zero] using hCut i (S.toDomSeq.sc_le _) hScale' β hβ hβ₁ 0
    have hh0 : 0 ≤ holderNorm S.L i V β f := holderNorm_nonneg
    have hconv := (hTransport.2 y' hy' β hβ hβ₁ f hf).2
    have h₁ := mul_le_mul_of_nonneg_right hsup hh0
    have h₂ := mul_le_mul_of_nonneg_right hsup (norm_nonneg f)
    have h₃ := mul_le_mul_of_nonneg_right hholder (norm_nonneg f)
    have hprod := walkCube_holder_product_family (i := i) V hβ h f
    have hprodSup : ‖fun k => hmulL h (f k)‖ ≤ ‖h‖ * ‖f‖ := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      intro k
      exact (walkCube_product_norm h (f k)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm f k) (norm_nonneg _))
    refine ⟨?_, ?_⟩
    · change _ ≤ H + (5 + Ch) * ‖f‖
      linarith only [hconv, h₁, h₂, h₃, hprod, hprodSup]
    · have hA := mul_le_mul_of_nonneg_right (show 1 ≤ 6 * Ch by linarith) hH0
      have hB := mul_le_mul_of_nonneg_right (show 5 + Ch ≤ 6 * Ch by linarith) (norm_nonneg f)
      change H + (5 + Ch) * ‖f‖ ≤ 6 * Ch * (H + ‖f‖)
      linarith only [hA, hB]

end

end CoreLean.WalkLocal
