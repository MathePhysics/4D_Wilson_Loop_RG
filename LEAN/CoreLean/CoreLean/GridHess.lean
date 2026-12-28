module

public import CoreLean.GridPerm
public import CoreLean.WilsonLoop.Proof.LatticeInvariance
public import CoreLean.GridCellBase
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The Hessian `Δ(𝐔)` across lattices

`sum_box_agree`: two sums over the sites of two tori agree when the summands vanish outside corresponding boxes and agree
on them. The terms of the Hessian form on a plaquette read the configuration and the forms on the bonds of the plaquette
(`plaq_agree`, `D1_agree`, `pexp_agree`, `hessTermBil_agree`). The terms do not depend on the order of the two directions of the
plaquette (`hessTermBil_swap`), so `Δ(𝐔)` and the current of a configuration permuted by a permutation `σ` of the
directions are the permuted ones, for every configuration (`hessOp_dirP`, `current_dirP`), and agree at sites where the data
agree along `σ` (`FAgreeP`, `hessOp_agreeP`, `Ds1_agreeP`, `D0Ds1_agreeP`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **Sums over two tori of summands supported in corresponding boxes.** -/
lemma sum_box_agree {M : Type*} [AddCommMonoid M] {n n' : ℕ} [NeZero n] [NeZero n'] (x : Site n) (x' : Site n')
    (R : ℕ) (hR : 2 * (R : ℤ) < (n : ℤ)) (hR' : 2 * (R : ℤ) < (n' : ℤ)) (f : Site n → M) (f' : Site n' → M)
    (hf : ∀ y, f y ≠ 0 → ∀ i, |(y i - x i).valMinAbs| ≤ (R : ℤ))
    (hf' : ∀ y', f' y' ≠ 0 → ∀ i, |(y' i - x' i).valMinAbs| ≤ (R : ℤ))
    (hff : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → f' (ofs x' v) = f (ofs x v)) :
    ∑ y', f' y' = ∑ y, f y := by
  symm
  refine Finset.sum_bij_ne_zero (fun y _ _ => ofs x' fun i => (y i - x i).valMinAbs)
    (fun _ _ _ => Finset.mem_univ _) (fun y₁ _ h₁ y₂ _ h₂ he => ?_) (fun y' _ h' => ?_) (fun y _ h => ?_)
  · have hv1 := hf y₁ h₁
    have hv2 := hf y₂ h₂
    have e1 := vma_ofs_sub x' (fun i => (y₁ i - x i).valMinAbs) (fun i => by have := hv1 i; omega)
    have e2 := vma_ofs_sub x' (fun i => (y₂ i - x i).valMinAbs) (fun i => by have := hv2 i; omega)
    have hv : (fun i => (y₁ i - x i).valMinAbs) = (fun i => (y₂ i - x i).valMinAbs) := by
      funext i
      rw [← e1 i, ← e2 i, he]
    rw [ofs_vma x y₁, ofs_vma x y₂, hv]
  · have hv := hf' y' h'
    refine ⟨ofs x fun i => (y' i - x' i).valMinAbs, Finset.mem_univ _, ?_, ?_⟩
    · rw [← hff _ hv, ← ofs_vma x' y']
      exact h'
    · have e := vma_ofs_sub x (fun i => (y' i - x' i).valMinAbs) (fun i => by have := hv i; omega)
      show ofs x' (fun i => ((ofs x fun i => (y' i - x' i).valMinAbs) i - x i).valMinAbs) = y'
      simp only [e]
      exact (ofs_vma x' y').symm
  · have hv := hf y h
    rw [hff _ hv, ← ofs_vma x y]

/-- The sites of a plaquette as shifts. -/
lemma add_two_units {m : ℕ} [NeZero m] (z : Site m) (μ ν : Fin 4) :
    z + CoreLean.unit m μ + CoreLean.unit m ν = ofs z (Pi.single μ 1 + Pi.single ν 1) := by
  rw [add_unit_eq_ofs, add_unit_eq_ofs, ofs_ofs]

lemma abs_single_add_le (μ ν i : Fin 4) : |((Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ)) i| ≤ 2 := by
  rw [Pi.add_apply]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_single_le_one μ i (c := 1) (by simp)
  have h2 := abs_single_le_one ν i (c := 1) (by simp)
  omega

/-- **The holonomy of a plaquette** reads the configuration on the box of the radius `3`. -/
lemma plaq_agree {n n' : ℕ} [NeZero n] [NeZero n'] {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'}
    (h : AgreeOn V V' y y' 3) (μ ν : Fin 4) : plaq V' μ ν y' = plaq V μ ν y := by
  have hv : ∀ o : Fin 4 → ℤ, (∀ i, |o i| ≤ 2) → ∀ ρ s, V'.val ⟨ofs y' o, ρ, s⟩ = V.val ⟨ofs y o, ρ, s⟩ :=
    fun o ho => val_agree h o (fun i => by have := ho i; omega)
  have b1 : V'.val ⟨y', μ, true⟩ = V.val ⟨y, μ, true⟩ := by
    have := hv 0 (fun i => by simp) μ true
    rwa [ofs_zero, ofs_zero] at this
  have b2 : V'.val ⟨y' + CoreLean.unit n' μ, ν, true⟩ = V.val ⟨y + CoreLean.unit n μ, ν, true⟩ := by
    rw [add_unit_eq_ofs, add_unit_eq_ofs]
    exact hv _ (fun i => (abs_single_le_one μ i (by simp)).trans (by norm_num)) ν true
  have b3 : V'.val ⟨y' + CoreLean.unit n' μ + CoreLean.unit n' ν, μ, false⟩ =
      V.val ⟨y + CoreLean.unit n μ + CoreLean.unit n ν, μ, false⟩ := by
    rw [add_two_units, add_two_units]
    exact hv _ (abs_single_add_le μ ν) μ false
  have b4 : V'.val ⟨y' + CoreLean.unit n' ν, ν, false⟩ = V.val ⟨y + CoreLean.unit n ν, ν, false⟩ := by
    rw [add_unit_eq_ofs, add_unit_eq_ofs]
    exact hv _ (fun i => (abs_single_le_one ν i (by simp)).trans (by norm_num)) ν false
  simp only [plaq, plaqPath, Config.hol, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  rw [b1, b2, b3, b4]

section Terms

variable {n n' : ℕ} [NeZero n] [NeZero n'] (a : ℂ)

/-- Forms agreeing on a box. -/
def FAgree (A : Form1 N n) (A' : Form1 N n') (y : Site n) (y' : Site n') (R : ℕ) : Prop :=
  ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ρ, A' ρ (ofs y' v) = A ρ (ofs y v)

omit [NeZero n] [NeZero n'] in
lemma FAgree.shift {A : Form1 N n} {A' : Form1 N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : FAgree A A' y y' R)
    (w : Fin 4 → ℤ) (R' : ℕ) (hw : ∀ i, |w i| + R' ≤ R) : FAgree A A' (ofs y w) (ofs y' w) R' := by
  intro v hv ρ
  rw [ofs_ofs, ofs_ofs]
  refine h (w + v) (fun i => ?_) ρ
  have := hw i
  have := hv i
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans (by omega)

omit [NeZero n] [NeZero n'] in
lemma FAgree.mono {A : Form1 N n} {A' : Form1 N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : FAgree A A' y y' R)
    {R' : ℕ} (hR : R' ≤ R) : FAgree A A' y y' R' :=
  fun v hv ρ => h v (fun i => (hv i).trans (by exact_mod_cast hR)) ρ

omit [NeZero n] [NeZero n'] in
lemma FAgree.zero {A : Form1 N n} {A' : Form1 N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : FAgree A A' y y' R)
    (ρ : Fin 4) : A' ρ y' = A ρ y := by
  have := h 0 (fun i => by simp) ρ
  rwa [ofs_zero, ofs_zero] at this

lemma FAgree.unit {A : Form1 N n} {A' : Form1 N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : FAgree A A' y y' R)
    (hR : 1 ≤ R) (μ ρ : Fin 4) : A' ρ (y' + CoreLean.unit n' μ) = A ρ (y + CoreLean.unit n μ) := by
  rw [add_unit_eq_ofs, add_unit_eq_ofs]
  exact h _ (fun i => (abs_single_le_one μ i (by simp)).trans (by exact_mod_cast hR)) ρ

omit [NeZero n] [NeZero n'] in
lemma AgreeOn.zero {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : AgreeOn V V' y y' R)
    (ρ : Fin 4) : V' ρ y' = V ρ y := by
  have := h 0 (fun i => by simp) ρ
  rwa [ofs_zero, ofs_zero] at this

/-- **`D1` at matching sites.** -/
lemma D1_agree {U : Config N n} {U' : Config N n'} {y : Site n} {y' : Site n'} (h : AgreeOn U U' y y' 1)
    {A : Form1 N n} {A' : Form1 N n'} (hA : FAgree A A' y y' 1) (μ ν : Fin 4) :
    D1 a U' A' μ ν y' = D1 a U A μ ν y := by
  unfold D1 Dfw
  rw [h.zero μ, h.zero ν, hA.zero ν, hA.zero μ, hA.unit le_rfl μ ν, hA.unit le_rfl ν μ]

/-- **The transported values on a plaquette at matching sites.** -/
lemma pexp_agree {U : Config N n} {U' : Config N n'} {y : Site n} {y' : Site n'} (h : AgreeOn U U' y y' 1)
    {A : Form1 N n} {A' : Form1 N n'} (hA : FAgree A A' y y' 1) (μ ν : Fin 4) :
    pexp A' U' μ ν y' = pexp A U μ ν y := by
  unfold pexp
  rw [h.zero μ, h.zero ν, hA.zero ν, hA.zero μ, hA.unit le_rfl μ ν, hA.unit le_rfl ν μ]

/-- **The terms of the Hessian form on a plaquette at matching sites.** -/
lemma hessTermBil_agree {U : Config N n} {U' : Config N n'} {y : Site n} {y' : Site n'} (h : AgreeOn U U' y y' 3)
    {A B : Form1 N n} {A' B' : Form1 N n'} (hA : FAgree A A' y y' 1) (hB : FAgree B B' y y' 1) (μ ν : Fin 4) :
    hessTermBil a A' B' U' μ ν y' = hessTermBil a A B U μ ν y := by
  unfold hessTermBil
  rw [D1_agree a (h.mono (by norm_num)) hA, D1_agree a (h.mono (by norm_num)) hB, plaq_agree h,
    pexp_agree (h.mono (by norm_num)) hA, pexp_agree (h.mono (by norm_num)) hB]

end Terms

section Single

variable {n n' : ℕ} [NeZero n] [NeZero n'] (a : ℂ)

/-- A shift of a site is the site only for the shift `0`, on small shifts. -/
lemma ofs_eq_self_iff (x : Site n) (u : Fin 4 → ℤ) (hu : ∀ i, 2 * |u i| < (n : ℤ)) : ofs x u = x ↔ u = 0 := by
  constructor
  · intro h
    funext i
    have := vma_ofs_sub x u hu i
    rw [h, sub_self, ZMod.valMinAbs_zero] at this
    exact this.symm
  · rintro rfl
    exact ofs_zero x

/-- **Forms concentrated on matching bonds agree** on the boxes around matching sites. -/
lemma single1_agree (κ : Fin 4) (x : Site n) (x' : Site n') (Z : Mat) (v : Fin 4 → ℤ) (R : ℕ)
    (hsm : ∀ i, |v i| + R ≤ 2) (hn : 2 * 2 < (n : ℤ)) (hn' : 2 * 2 < (n' : ℤ)) :
    FAgree (single1 κ x Z) (single1 κ x' Z) (ofs x v) (ofs x' v) R := by
  intro w hw ρ
  rw [ofs_ofs, ofs_ofs]
  have hs : ∀ i, |(v + w) i| ≤ 2 := fun i => by
    rw [Pi.add_apply]; have := hsm i; have := hw i; exact (abs_add_le _ _).trans (by omega)
  have e1 := ofs_eq_self_iff x (v + w) (fun i => by have := hs i; omega)
  have e2 := ofs_eq_self_iff x' (v + w) (fun i => by have := hs i; omega)
  unfold single1
  by_cases hρ : ρ = κ
  · subst hρ
    rw [Pi.single_eq_same, Pi.single_eq_same]
    by_cases h0 : v + w = 0
    · rw [e1.2 h0, e2.2 h0, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun h => h0 (e2.1 h)), Pi.single_eq_of_ne (fun h => h0 (e1.1 h))]
  · rw [Pi.single_eq_of_ne hρ, Pi.single_eq_of_ne hρ]
    rfl

/-- **A term of the Hessian form against a form concentrated on one bond** vanishes unless the plaquette is within the
distance `1` of the bond. -/
lemma hessTermBil_single_near (A : Form1 N n) (U : Config N n) (κ : Fin 4) (x : Site n) (Z : Mat) (μ ν : Fin 4)
    (y : Site n) (hn : 2 * 2 < (n : ℤ)) (h : hessTermBil a A (single1 κ x Z) U μ ν y ≠ 0) :
    ∀ i, |(y i - x i).valMinAbs| ≤ 1 := by
  by_contra hfar
  push Not at hfar
  obtain ⟨i, hi⟩ := hfar
  -- the bond `(x, κ)` is not a bond of the plaquette
  have hne : ∀ w : Fin 4 → ℤ, (∀ j, |w j| ≤ 1) → ofs y w ≠ x := by
    intro w hw he
    have h1 : y = ofs x (-w) := by rw [← he, ofs_ofs, add_neg_cancel, ofs_zero]
    have h2 := vma_ofs_sub x (-w) (fun j => by rw [Pi.neg_apply, abs_neg]; have := hw j; omega) i
    rw [← h1, Pi.neg_apply] at h2
    rw [h2, abs_neg] at hi
    have := hw i
    omega
  have hB : ∀ ρ (w : Fin 4 → ℤ), (∀ j, |w j| ≤ 1) → single1 κ x Z ρ (ofs y w) = 0 := fun ρ w hw => by
    unfold single1
    by_cases hρ : ρ = κ
    · subst hρ; rw [Pi.single_eq_same, Pi.single_eq_of_ne (hne w hw)]
    · rw [Pi.single_eq_of_ne hρ]; rfl
  have hB0 : ∀ ρ, single1 κ x Z ρ y = 0 := fun ρ => by
    have := hB ρ 0 (fun j => by simp); rwa [ofs_zero] at this
  have hBu : ∀ ρ σ, single1 κ x Z ρ (y + CoreLean.unit n σ) = 0 := fun ρ σ => by
    rw [add_unit_eq_ofs]; exact hB ρ _ (fun j => abs_single_le_one σ j (by simp))
  apply h
  have hD : D1 a U (single1 κ x Z) μ ν y = 0 := by
    unfold D1 Dfw; rw [hB0, hB0, hBu, hBu]; simp [Ad]
  have hP : pexp (single1 κ x Z) U μ ν y = 0 := by
    unfold pexp; rw [hB0, hB0, hBu, hBu]; simp [Ad]
  unfold hessTermBil
  rw [hD, hP]
  simp [commPBil, brk, ntr]

end Single

section Op

variable {n n' : ℕ} [NeZero n] [NeZero n'] (a : ℂ)

/-- **The Hessian form against forms concentrated on matching bonds.** -/
lemma hessBil_single_agree {U : Config N n} {U' : Config N n'} {x : Site n} {x' : Site n'} (h : AgreeOn U U' x x' 4)
    {A : Form1 N n} {A' : Form1 N n'} (hA : FAgree A A' x x' 2) (κ : Fin 4) (Z : Mat) (hn : 2 * 4 < (n : ℤ))
    (hn' : 2 * 4 < (n' : ℤ)) : hessBil a A' (single1 κ x' Z) U' = hessBil a A (single1 κ x Z) U := by
  unfold hessBil
  refine sum_box_agree x x' 1 (by omega) (by omega) _ _ (fun y hy => ?_) (fun y hy => ?_) (fun v hv => ?_)
  · obtain ⟨μ, -, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨ν, -, hν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    split_ifs at hν
    · exact hessTermBil_single_near a A U κ x Z μ ν y (by omega) hν
    · exact absurd rfl hν
  · obtain ⟨μ, -, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨ν, -, hν⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    split_ifs at hν
    · exact hessTermBil_single_near a A' U' κ x' Z μ ν y (by omega) hν
    · exact absurd rfl hν
  · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · exact hessTermBil_agree a (h.shift v 3 fun i => by have := hv i; omega)
        (hA.shift v 1 fun i => by have := hv i; omega)
        (single1_agree κ x x' Z v 1 (fun i => by have := hv i; omega) (by omega) (by omega)) μ ν
    · rfl

/-- **`Δ'(𝐔)` at matching bonds.** -/
lemma hessOp'_agree [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {U : Config N n} {U' : Config N n'}
    {x : Site n} {x' : Site n'} (h : AgreeOn U U' x x' 4) {A : Form1 N n} {A' : Form1 N n'}
    (hA : FAgree A A' x x' 2) (κ : Fin 4) (hn : 2 * 4 < (n : ℤ)) (hn' : 2 * 4 < (n' : ℤ)) :
    hessOp' a hG U' A' κ x' = hessOp' a hG U A κ x := by
  have hF : (hessBilL a A' U').comp ((LinearMap.single ℂ (fun _ : Fin 4 => Site n' → Mat) κ).comp
        ((LinearMap.single ℂ (fun _ : Site n' => Mat) x').comp (GaugeGroup.lieCSubmodule hG).subtype)) =
      (hessBilL a A U).comp ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) κ).comp
        ((LinearMap.single ℂ (fun _ : Site n => Mat) x).comp (GaugeGroup.lieCSubmodule hG).subtype)) := by
    ext Z
    exact hessBil_single_agree a h hA κ Z.1 hn hn'
  unfold hessOp'
  rw [hF]

/-- **`Δ(𝐔)` at matching bonds** reads the configuration on the box of the radius `4` and the form on that of the
radius `2`. -/
lemma hessOp_agree [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {U : Config N n} {U' : Config N n'}
    {x : Site n} {x' : Site n'} (h : AgreeOn U U' x x' 4) {A : Form1 N n} {A' : Form1 N n'}
    (hA : FAgree A A' x x' 2) (κ : Fin 4) (hn : 2 * 4 < (n : ℤ)) (hn' : 2 * 4 < (n' : ℤ)) :
    hessOp a hG U' A' κ x' = hessOp a hG U A κ x := by
  unfold hessOp
  simp only [Pi.add_apply]
  rw [hessOp'_agree a hG h hA κ hn hn', add_left_inj]
  unfold Ds2
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · unfold Dbw
    have hv : U'.val ⟨x', ν, false⟩ = U.val ⟨x, ν, false⟩ := by
      have := val_agree h 0 (fun i => by simp) ν false
      rwa [ofs_zero, ofs_zero] at this
    have hw : ∀ i, |(Pi.single ν (-1 : ℤ) : Fin 4 → ℤ) i| + 1 ≤ 4 := fun i => by
      have := abs_single_le_one ν i (c := -1) (by simp); omega
    have hw2 : ∀ i, |(Pi.single ν (-1 : ℤ) : Fin 4 → ℤ) i| + 1 ≤ 2 := fun i => by
      have := abs_single_le_one ν i (c := -1) (by simp); omega
    rw [hv, sub_unit_eq_ofs, sub_unit_eq_ofs, D1_agree a (h.shift _ 1 hw) (hA.shift _ 1 hw2) ν κ,
      D1_agree a (h.mono (by norm_num)) (hA.mono (by norm_num)) ν κ]
  · rfl

end Op

section Swap

variable {n : ℕ} [NeZero n] (a : ℂ)

/-- **The terms of the Hessian form do not depend on the order of the two directions of the plaquette**: `D_𝐔A`, `Im 𝐔(∂p)`, and
the sum of the commutators change the sign. -/
lemma hessTermBil_swap (A B : Form1 N n) (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    hessTermBil a A B U ν μ x = hessTermBil a A B U μ ν x := by
  have hD : ∀ C : Form1 N n, D1 a U C ν μ x = -D1 a U C μ ν x := fun C => by simp only [D1, neg_sub]
  have hP : commPBil (pexp A U ν μ x) (pexp B U ν μ x) = -commPBil (pexp A U μ ν x) (pexp B U μ ν x) := by
    simp only [commPBil, plaqPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pexp, brk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Ad_neg]
    rw [← smul_neg]
    congr 1
    noncomm_ring
  unfold hessTermBil
  rw [hD, hD, hP, plaq_swap, reW_inv, imW_inv, neg_mul_neg, neg_mul_neg, neg_mul_neg]

end Swap

section Perm

open RetainedSmallField

variable {n : ℕ} [NeZero n] (a : ℂ) (σ : Equiv.Perm (Fin 4))

/-- The transport of `1`-forms along `σ`: `(σ_*A)_{σ(μ)}(Px) = A_μ(x)`. -/
def permForm (A : Form1 N n) : Form1 N n := fun ν y => A (σ.symm ν) ((dirP σ).inv y)

lemma permForm_apply (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    permForm σ A (σ μ) ((dirP σ).apply x) = A μ x := by
  unfold permForm
  rw [Equiv.symm_apply_apply, SignedPerm.inv_apply']

lemma config_dirP' (V : Config N n) (μ : Fin 4) (x : Site n) :
    (dirP σ).config 0 V (σ μ) ((dirP σ).apply x) = V μ x := by
  show V (σ.symm (σ μ)) ((dirP σ).inv ((dirP σ).apply x - 0)) = _
  rw [Equiv.symm_apply_apply, sub_zero, SignedPerm.inv_apply']

lemma dirP_apply_unit (μ : Fin 4) (x : Site n) :
    (dirP σ).apply x + CoreLean.unit n (σ μ) = (dirP σ).apply (x + CoreLean.unit n μ) := by
  rw [SignedPerm.apply_add, SignedPerm.apply_unit]
  rfl

lemma dirP_apply_sub_unit (μ : Fin 4) (x : Site n) :
    (dirP σ).apply x - CoreLean.unit n (σ μ) = (dirP σ).apply (x - CoreLean.unit n μ) := by
  rw [sub_eq_iff_eq_add, dirP_apply_unit, sub_add_cancel]

lemma plaq_dirP (V : Config N n) (μ ν : Fin 4) (x : Site n) :
    plaq ((dirP σ).config 0 V) (σ μ) (σ ν) ((dirP σ).apply x) = plaq V μ ν x := by
  rw [plaq_eq, plaq_eq, dirP_apply_unit, dirP_apply_unit, config_dirP', config_dirP', config_dirP', config_dirP']

lemma D1_dirP (V : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a ((dirP σ).config 0 V) (permForm σ A) (σ μ) (σ ν) ((dirP σ).apply x) = D1 a V A μ ν x := by
  unfold D1 Dfw
  rw [dirP_apply_unit, dirP_apply_unit, config_dirP', config_dirP', permForm_apply, permForm_apply, permForm_apply,
    permForm_apply]

lemma pexp_dirP (V : Config N n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    pexp (permForm σ A) ((dirP σ).config 0 V) (σ μ) (σ ν) ((dirP σ).apply x) = pexp A V μ ν x := by
  unfold pexp
  rw [dirP_apply_unit, dirP_apply_unit, config_dirP', config_dirP', permForm_apply, permForm_apply, permForm_apply,
    permForm_apply]

lemma single1_dirP (κ : Fin 4) (x : Site n) (Z : Mat) :
    single1 (σ κ) ((dirP σ).apply x) Z = permForm σ (single1 κ x Z) := by
  funext ν y
  obtain ⟨μ, rfl⟩ := σ.surjective ν
  obtain ⟨z, rfl⟩ : ∃ z, (dirP σ).apply z = y := ⟨(dirP σ).inv y, SignedPerm.apply_inv' _ _⟩
  rw [permForm_apply]
  unfold single1
  by_cases hμ : μ = κ
  · subst hμ
    rw [Pi.single_eq_same, Pi.single_eq_same]
    by_cases hz : z = x
    · subst hz; rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hz, Pi.single_eq_of_ne fun h => hz (by
        have := congrArg (dirP σ).inv h; rwa [SignedPerm.inv_apply', SignedPerm.inv_apply'] at this)]
  · rw [Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne fun h => hμ (σ.injective h)]
    rfl

/-- **The Hessian form of the permuted data is that of the data.** -/
lemma hessBil_dirP (A B : Form1 N n) (V : Config N n) :
    hessBil a (permForm σ A) (permForm σ B) ((dirP σ).config 0 V) = hessBil a A B V := by
  unfold hessBil
  refine (Fintype.sum_equiv ((dirP σ).siteEquiv 0) _ _ fun x => ?_).symm
  have e : (dirP σ).siteEquiv 0 x = (dirP σ).apply x := add_zero _
  rw [e, ← sum_lt_comp_perm _ (fun μ ν => hessTermBil_swap a (permForm σ A) (permForm σ B) _ μ ν _) σ]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · unfold hessTermBil
    rw [D1_dirP, D1_dirP, plaq_dirP, pexp_dirP, pexp_dirP]
  · rfl

/-- **The operator `D^*_𝐔` on antisymmetric `2`-forms of the permuted data.** -/
lemma Ds2_dirP (V : Config N n) (F F' : Form2 N n)
    (hF : ∀ μ ν x, F' (σ μ) (σ ν) ((dirP σ).apply x) = F μ ν x) (κ : Fin 4) (x : Site n) :
    Ds2 a ((dirP σ).config 0 V) F' (σ κ) ((dirP σ).apply x) = Ds2 a V F κ x := by
  unfold Ds2
  refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun ν _ => ?_)
  simp only [ne_eq, σ.injective.eq_iff]
  split_ifs
  · rfl
  · unfold Dbw
    simp only [Config.val, Bool.false_eq_true, ite_false]
    rw [dirP_apply_sub_unit, config_dirP', hF, hF]

/-- **`Δ(𝐔)` of the permuted data** is the permuted `Δ(𝐔)A`, for every configuration. -/
theorem hessOp_dirP [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (V : Config N n) (A : Form1 N n) (κ : Fin 4)
    (x : Site n) :
    hessOp a hG ((dirP σ).config 0 V) (permForm σ A) (σ κ) ((dirP σ).apply x) = hessOp a hG V A κ x := by
  refine congrArg₂ (· + ·) (Ds2_dirP a σ V (D1 a V A) _ (fun μ ν x => D1_dirP a σ V A μ ν x) κ x) ?_
  have hF : (hessBilL a (permForm σ A) ((dirP σ).config 0 V)).comp
        ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) (σ κ)).comp
          ((LinearMap.single ℂ (fun _ : Site n => Mat) ((dirP σ).apply x)).comp (GaugeGroup.lieCSubmodule hG).subtype)) =
      (hessBilL a A V).comp ((LinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) κ).comp
        ((LinearMap.single ℂ (fun _ : Site n => Mat) x).comp (GaugeGroup.lieCSubmodule hG).subtype)) := by
    ext Z
    show hessBil a (permForm σ A) (single1 (σ κ) ((dirP σ).apply x) Z.1) _ = hessBil a A (single1 κ x Z.1) V
    rw [single1_dirP, hessBil_dirP]
  unfold hessOp'
  rw [hF]

/-- **The current of the permuted configuration** is the permuted current, for every configuration. -/
theorem current_dirP {G : GaugeGroup N} (hG : G.LieInput) (V : Config N n) (κ : Fin 4) (x : Site n) :
    current a hG ((dirP σ).config 0 V) (σ κ) ((dirP σ).apply x) = current a hG V κ x :=
  Ds2_dirP a σ V _ _ (fun μ ν x => by unfold curv; rw [plaq_dirP]) κ x

end Perm

section AgreeP

open RetainedSmallField

variable {n n' : ℕ} [NeZero n] [NeZero n'] (a : ℂ) {σ : Equiv.Perm (Fin 4)}

/-- **Forms agreeing on boxes along `σ`**: `A'_{σ(ρ)}(y' + Pv) = A_ρ(y + v)` for `|v_i| ≤ R`. -/
def FAgreeP (σ : Equiv.Perm (Fin 4)) (A : Form1 N n) (A' : Form1 N n') (y : Site n) (y' : Site n') (R : ℕ) : Prop :=
  ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ρ, A' (σ ρ) (ofs y' (v ∘ σ.symm)) = A ρ (ofs y v)

omit [NeZero n] [NeZero n'] in
lemma FAgreeP.mono {A : Form1 N n} {A' : Form1 N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : FAgreeP σ A A' y y' R)
    {R' : ℕ} (hR : R' ≤ R) : FAgreeP σ A A' y y' R' :=
  fun v hv ρ => h v (fun i => (hv i).trans (by exact_mod_cast hR)) ρ

omit [NeZero n] [NeZero n'] in
lemma FAgreeP.shift {A : Form1 N n} {A' : Form1 N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : FAgreeP σ A A' y y' R)
    (w : Fin 4 → ℤ) (R' : ℕ) (hw : ∀ i, |w i| + R' ≤ R) : FAgreeP σ A A' (ofs y w) (ofs y' (w ∘ σ.symm)) R' := by
  intro v hv ρ
  rw [ofs_ofs, ofs_ofs]
  refine h (w + v) (fun i => ?_) ρ
  have := hw i
  have := hv i
  rw [Pi.add_apply]
  exact (abs_add_le _ _).trans (by omega)

omit [NeZero n] [NeZero n'] in
lemma FAgreeP.zero {A : Form1 N n} {A' : Form1 N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : FAgreeP σ A A' y y' R)
    (ρ : Fin 4) : A' (σ ρ) y' = A ρ y := by
  have := h 0 (fun i => by simp) ρ
  rwa [show (0 : Fin 4 → ℤ) ∘ σ.symm = 0 from rfl, ofs_zero, ofs_zero] at this

omit [NeZero n] [NeZero n'] in
lemma AgreeP.zero {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : AgreeP σ V V' y y' R)
    (ρ : Fin 4) : V' (σ ρ) y' = V ρ y := by
  have := h 0 (fun i => by simp) ρ
  rwa [show (0 : Fin 4 → ℤ) ∘ σ.symm = 0 from rfl, ofs_zero, ofs_zero] at this

omit [NeZero n'] in
/-- **Agreement of forms along `σ` is agreement with the permuted form.** -/
lemma FAgreeP.toOn {A : Form1 N n} {A' : Form1 N n'} {y : Site n} {y' : Site n'} {R : ℕ} (h : FAgreeP σ A A' y y' R) :
    FAgree (permForm σ A) A' ((dirP σ).apply y) y' R := by
  intro w hw ν
  obtain ⟨μ, rfl⟩ := σ.surjective ν
  have hv : w = (w ∘ σ) ∘ σ.symm := by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  have e : ofs ((dirP σ).apply y) w = (dirP σ).apply (ofs y (w ∘ σ)) := by
    rw [dirP_apply, dirP_apply]
    funext i
    simp [ofs]
  rw [e, permForm_apply, ← h (w ∘ σ) (fun i => hw _) μ, ← hv]

/-- **`Δ(𝐔)` at bonds matching along `σ`.** -/
lemma hessOp_agreeP [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {U : Config N n} {U' : Config N n'}
    {x : Site n} {x' : Site n'} (h : AgreeP σ U U' x x' 4) {A : Form1 N n} {A' : Form1 N n'}
    (hA : FAgreeP σ A A' x x' 2) (κ : Fin 4) (hn : 2 * 4 < (n : ℤ)) (hn' : 2 * 4 < (n' : ℤ)) :
    hessOp a hG U' A' (σ κ) x' = hessOp a hG U A κ x :=
  (hessOp_agree a hG h.toOn hA.toOn (σ κ) hn hn').trans (hessOp_dirP a σ hG U A κ x)

/-- **`D^*_𝐔A` at sites matching along `σ`.** -/
lemma Ds1_agreeP {U : Config N n} {U' : Config N n'} {y : Site n} {y' : Site n'} (h : AgreeP σ U U' y y' 2)
    {A : Form1 N n} {A' : Form1 N n'} (hA : FAgreeP σ A A' y y' 1) : Ds1 a U' A' y' = Ds1 a U A y := by
  unfold Ds1 Dbw
  refine (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun μ _ => ?_)
  simp only [Config.val, Bool.false_eq_true, ite_false]
  have hm : ∀ i, |(Pi.single μ (-1 : ℤ) : Fin 4 → ℤ) i| ≤ 1 := fun i => abs_single_le_one μ i (by simp)
  have h1 := h _ (fun i => (hm i).trans (by norm_num)) μ
  have h2 := hA _ hm μ
  rw [single_comp_symm] at h1 h2
  rw [sub_unit_eq_ofs, sub_unit_eq_ofs, h1, h2, hA.zero μ]

/-- **`D_𝐔D^*_𝐔A` at bonds matching along `σ`.** -/
lemma D0Ds1_agreeP {U : Config N n} {U' : Config N n'} {y : Site n} {y' : Site n'} (h : AgreeP σ U U' y y' 3)
    {A : Form1 N n} {A' : Form1 N n'} (hA : FAgreeP σ A A' y y' 2) (κ : Fin 4) :
    D0 a U' (Ds1 a U' A') (σ κ) y' = D0 a U (Ds1 a U A) κ y := by
  unfold D0 Dfw
  have hs : ∀ i, |(Pi.single κ (1 : ℤ) : Fin 4 → ℤ) i| + 2 ≤ 3 := fun i => by
    have := abs_single_le_one κ i (c := 1) (by simp); omega
  have hs1 : ∀ i, |(Pi.single κ (1 : ℤ) : Fin 4 → ℤ) i| + 1 ≤ 2 := fun i => by
    have := abs_single_le_one κ i (c := 1) (by simp); omega
  have h1 := h.shift _ 2 hs
  have h2 := hA.shift _ 1 hs1
  rw [single_comp_symm] at h1 h2
  rw [h.zero κ, Ds1_agreeP a (h.mono (by norm_num)) (hA.mono (by norm_num)), add_unit_eq_ofs, add_unit_eq_ofs,
    Ds1_agreeP a h1 h2]

end AgreeP

end GridMaps
end CoreLean
