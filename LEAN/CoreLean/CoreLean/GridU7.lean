module

public import CoreLean.GridU6

@[expose] public section

/-! # The operator `𝒢` of the gauge fixing across lattices

`𝒢 = Σ_{y ∈ Γ_{n+1}}Σ_{x}B̃ᵀ(Ly, x)B̃(Ly, x)` (`g2op`) is written for an arbitrary `h` and an arbitrary set of the
sites of `T^{(n+1)}` (`btilTG`, `g2opG`; `g2op` is the case `h = h_S`, the set `Γ_{n+1}`), so that two lattices with
equal `h` have the same index set of the paths. The value of `B̃ᵀ(y, x)M` at a bond is determined by `B̃(y, x)` of the
form concentrated there (`btilTG_entry`), so it agrees at corresponding bonds (`btilTG_corr`) and vanishes outside the
box of the radius `4h + 1` of `y` (`btilTG_far`). Hence at a bond `(μ, z)` only the sites `y` with `Ly` within `4h+1`
of `z` contribute, and these correspond for two lattices on which the configurations and the forms agree near `z`,
with the sets of the sites corresponding near `z` (`g2opG_corr`).
* `mat_eq_of_ntr`, `btilTG`, `btilTG_entry`, `btilTG_corr`, `btilTG_far`, `g2opG`, `g2op_eq_g2opG`, `g2opG_corr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices LatticePaths RelativeAverage RetainedUnit BlockPaths MultiscaleAverages

variable {N : ℕ} [NeZero N]

/-- **A matrix is determined by its normalised traces against all matrices.** -/
lemma mat_eq_of_ntr {A B : Matrix (Fin N) (Fin N) ℂ} (h : ∀ Z, ntr (Z * A) = ntr (Z * B)) : A = B := by
  ext a b
  have h1 := h (Matrix.single b a 1)
  rw [ntr, ntr, Matrix.trace_single_mul, Matrix.trace_single_mul, one_smul, one_smul] at h1
  have hN : (N : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne N))
  exact mul_left_cancel₀ hN h1

section Gen

variable {n : ℕ} [NeZero n]

/-- **`B̃ᵀ(y, x)`** for an arbitrary `h`: the transpose of `B̃(y, x)` for the pairings `Σ ntr`. -/
def btilTG (h : ℕ) (V : Config N n) (y : Site n) (x : Pts h) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Form1 N n :=
  ConcretePairing.transpose (ConcretePairing.pairForm1 (1 : ℂ)) (WalkFamilies.ntrP (N := N))
    (by simpa using ConcretePairing.pairForm1_nondegenerate (N := N) (n := n) (r := 1) one_pos)
    (Btil V y h x).toLinearMap

/-- **The value of `B̃ᵀ(y, x)M` at a bond**: `ntr(Z(B̃ᵀM)(b)) = ntr(M B̃(δ_bZ))`. -/
lemma btilTG_entry (h : ℕ) (V : Config N n) (y : Site n) (x : Pts h) (M : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin 4 × Site n) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ntr (Z * btilTG h V y x M b.1 b.2) = ntr (M * Btil V y h x (deltaB b Z)) := by
  rw [← pairForm1_deltaB, ConcretePairing.pairForm1_symm, btilTG, ConcretePairing.transpose_spec,
    WalkFamilies.ntrP_apply]
  rfl

end Gen

section Corr

variable {n n' : ℕ} [NeZero n] [NeZero n']

/-- **`B̃ᵀ(y, x)M` agrees at corresponding bonds** for agreeing configurations. -/
lemma btilTG_corr {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (hV : AgreeOn V V' y y' R) (h : ℕ) (hR : 4 * h + 1 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) (x : Pts h) (M : Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) (w : Fin 4 → ℤ)
    (hw : ∀ i, |w i| ≤ (R : ℤ)) :
    btilTG h V' y' x M μ (ofs y' w) = btilTG h V y x M μ (ofs y w) := by
  refine mat_eq_of_ntr fun Z => ?_
  rw [btilTG_entry h V' y' x M (μ, ofs y' w) Z, btilTG_entry h V y x M (μ, ofs y w) Z,
    Btil_agree hV h hR hRn hRn' (deltaB_agree_ofs y y' μ w R hw hRn hRn' Z) x]

/-- **`B̃ᵀ(y, x)M` at bonds which correspond along `σ`**, for `σ = 1` or if the transports from `y` do not depend on the first
path. -/
lemma btilTG_corrP {σ : Equiv.Perm (Fin 4)} {V : Config N n} {V' : Config N n'} {y : Site n} {y' : Site n'} {R : ℕ}
    (hV : AgreeP σ V V' y y' R) (h : ℕ) (hR : 4 * h + 1 ≤ R) (hRn : 2 * (R : ℤ) < (n : ℤ))
    (hRn' : 2 * (R : ℤ) < (n' : ℤ)) (hg : σ = 1 ∨ GoodAt V y h) (x : Pts h) (M : Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4)
    (w : Fin 4 → ℤ) (hw : ∀ i, |w i| ≤ (R : ℤ)) :
    btilTG h V' y' (RetainedSmallField.SignedPerm.ptsP (dirP σ) x) M (σ μ) (ofs y' (w ∘ σ.symm)) =
      btilTG h V y x M μ (ofs y w) := by
  refine mat_eq_of_ntr fun Z => ?_
  rw [btilTG_entry h V' y' _ M (σ μ, ofs y' (w ∘ σ.symm)) Z, btilTG_entry h V y x M (μ, ofs y w) Z,
    Btil_agreeP hV h hR hRn hRn' (deltaB_agreeP_ofs σ y y' μ w R hw hRn hRn' Z) hg x]

/-- **`B̃ᵀ(y, x)M` vanishes outside the box of the radius `4h + 1` of `y`.** -/
lemma btilTG_far {V : Config N n} {y : Site n} (h : ℕ) (hRn : 2 * ((4 * h + 1 : ℕ) : ℤ) < (n : ℤ)) (x : Pts h)
    (M : Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) {w : Site n}
    (hfar : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * h + 1 : ℕ) : ℤ)) → ofs y v ≠ w) :
    btilTG h V y x M μ w = 0 := by
  refine mat_eq_of_ntr fun Z => ?_
  rw [btilTG_entry h V y x M (μ, w) Z, mul_zero]
  have h0 : Btil V y h x (deltaB (μ, w) Z) = Btil V y h x 0 := by
    refine Btil_agree (V' := V) (y' := y) (fun _ _ _ => rfl) h le_rfl hRn hRn (fun v hv ν => ?_) x
    rw [deltaB_apply]
    simp only [Pi.zero_apply]
    rw [if_neg]
    rintro ⟨-, e⟩
    exact hfar v hv e
  rw [h0, map_zero, mul_zero]

end Corr

section Op

variable {h m k : ℕ}

open Classical in
/-- **`𝒢` for an arbitrary `h` and an arbitrary set `P` of the sites of `T^{(n+1)}`.** -/
def g2opG (h m k n : ℕ) [NeZero (nn h m k n)] (P : Site (nn h m k (n + 1)) → Prop) (V : Config N (nn h m k n)) :
    Form1 N (nn h m k n) →ₗ[ℂ] Form1 N (nn h m k n) :=
  ∑ y ∈ Finset.univ.filter P, ∑ x ∈ Finset.univ.filter (fun x : Pts h => offP h x ≠ 0),
    btilTG h V (up h m k n y) x ∘ₗ (Btil V (up h m k n y) h x).toLinearMap

/-- `g2op` is `g2opG` with `h = h_S` and the set `Γ_{n+1}`. -/
lemma g2op_eq_g2opG (S : SeqDom) (n : ℕ) (V : Config N (nn (SequenceAverages.hS S) S.mT S.k n)) :
    WalkFamilies.g2op S n V = g2opG (SequenceAverages.hS S) S.mT S.k n
      (fun y => RetainedGauge.levelPoint S (n + 1) y ∈ S.Γ (n + 1)) V := rfl

/-- **`𝒢` at corresponding bonds of two lattices with equal `h`**: for configurations and forms agreeing on the box
of the radius `R ≥ 8h + 2` along `σ`, with the sites `y` of the coarse lattices whose first ends lie within `4h + 1` of the
bond, in `P` and in `P'`, corresponding, for `σ = 1` or if the transports from the sites within `4h + 1` do not depend on the
first path. -/
theorem g2opG_corr {σ : Equiv.Perm (Fin 4)} (h : ℕ) {m k m' k' n : ℕ} [NeZero (nn h m k n)] [NeZero (nn h m' k' n)] (hk : n < k) (hk' : n < k')
    (P : Site (nn h m k (n + 1)) → Prop) (P' : Site (nn h m' k' (n + 1)) → Prop)
    (V : Config N (nn h m k n)) (V' : Config N (nn h m' k' n)) (B : Form1 N (nn h m k n))
    (B' : Form1 N (nn h m' k' n)) (μ : Fin 4) (z : Site (nn h m k n)) (z' : Site (nn h m' k' n)) (R : ℕ)
    (hR : 8 * h + 2 ≤ R) (hRn : 2 * (R : ℤ) < (nn h m k n : ℤ)) (hRn' : 2 * (R : ℤ) < (nn h m' k' n : ℤ))
    (hV : AgreeP σ V V' z z' R)
    (hB : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) → ∀ ν, B' (σ ν) (ofs z' (v ∘ σ.symm)) = B ν (ofs z v))
    (hcorr : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((4 * h + 1 : ℕ) : ℤ)) →
      ((∃ y, up h m k n y = ofs z w ∧ P y) ↔ (∃ y', up h m' k' n y' = ofs z' (w ∘ σ.symm) ∧ P' y')))
    (hg : σ = 1 ∨ ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((4 * h + 1 : ℕ) : ℤ)) → (∃ y, up h m k n y = ofs z w ∧ P y) →
      GoodAt V (ofs z w) h) :
    g2opG h m' k' n P' V' B' (σ μ) z' = g2opG h m k n P V B μ z := by
  classical
  have hD : 2 * ((4 * h + 1 : ℕ) : ℤ) < (nn h m k n : ℤ) := by push_cast at hRn ⊢; omega
  have hD' : 2 * ((4 * h + 1 : ℕ) : ℤ) < (nn h m' k' n : ℤ) := by push_cast at hRn' ⊢; omega
  -- the term of a coarse site
  set t := fun y : Site (nn h m k (n + 1)) => ∑ x ∈ Finset.univ.filter (fun x : Pts h => offP h x ≠ 0),
    btilTG h V (up h m k n y) x (Btil V (up h m k n y) h x B) μ z with ht
  set t' := fun y' : Site (nn h m' k' (n + 1)) => ∑ x ∈ Finset.univ.filter (fun x : Pts h => offP h x ≠ 0),
    btilTG h V' (up h m' k' n y') x (Btil V' (up h m' k' n y') h x B') (σ μ) z' with ht'
  have hL : g2opG h m k n P V B μ z = ∑ y ∈ Finset.univ.filter P, t y := by
    simp only [g2opG, LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_apply, ht]
    rfl
  have hL' : g2opG h m' k' n P' V' B' (σ μ) z' = ∑ y' ∈ Finset.univ.filter P', t' y' := by
    simp only [g2opG, LinearMap.sum_apply, LinearMap.comp_apply, Finset.sum_apply, ht']
    rfl
  rw [hL, hL']
  -- a nonzero term has its coarse site near the bond
  have hnear : ∀ y, t y ≠ 0 → ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((4 * h + 1 : ℕ) : ℤ)) ∧ up h m k n y = ofs z w := by
    intro y hy
    by_contra hc
    push_neg at hc
    refine hy (Finset.sum_eq_zero fun x _ => btilTG_far h hD x _ μ fun v hv e => ?_)
    refine hc (-v) (fun i => by rw [Pi.neg_apply, abs_neg]; exact hv i) ?_
    rw [← e, ofs_ofs, add_neg_cancel, ofs_zero]
  have hnear' : ∀ y', t' y' ≠ 0 →
      ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((4 * h + 1 : ℕ) : ℤ)) ∧ up h m' k' n y' = ofs z' w := by
    intro y hy
    by_contra hc
    push_neg at hc
    refine hy (Finset.sum_eq_zero fun x _ => btilTG_far h hD' x _ (σ μ) fun v hv e => ?_)
    refine hc (-v) (fun i => by rw [Pi.neg_apply, abs_neg]; exact hv i) ?_
    rw [← e, ofs_ofs, add_neg_cancel, ofs_zero]
  -- the terms at corresponding coarse sites agree
  have hterm : ∀ (y : Site (nn h m k (n + 1))) (y' : Site (nn h m' k' (n + 1))) (w : Fin 4 → ℤ),
      (∀ i, |w i| ≤ ((4 * h + 1 : ℕ) : ℤ)) → P y → up h m k n y = ofs z w → up h m' k' n y' = ofs z' (w ∘ σ.symm) → t' y' = t y := by
    intro y y' w hw hPy e e'
    rw [ht, ht']
    dsimp only
    rw [e, e']
    symm
    refine Finset.sum_equiv ((dirP σ).ptsEquiv h) (fun x => ?_) (fun x _ => ?_)
    · have e0 : offP h ((dirP σ).ptsEquiv h x) = offP h x ∘ σ.symm := by
        show offP h (RetainedSmallField.SignedPerm.ptsP (dirP σ) x) = _
        rw [RetainedSmallField.SignedPerm.offP_ptsP, dirP_intP]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e0]
      exact not_congr ⟨fun h => by rw [h]; rfl, fun h => σ.symm.surjective.injective_comp_right (h.trans rfl)⟩
    symm
    have hwR : ∀ i, |w i| + ((4 * h + 1 : ℕ) : ℤ) ≤ (R : ℤ) := fun i => by
      have := hw i
      push_cast at this ⊢
      omega
    have hVs := hV.shift w (4 * h + 1) hwR
    have hBs : ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ ((4 * h + 1 : ℕ) : ℤ)) → ∀ ν,
        B' (σ ν) (ofs (ofs z' (w ∘ σ.symm)) (v ∘ σ.symm)) = B ν (ofs (ofs z w) v) := fun v hv ν => by
      rw [ofs_ofs, ofs_ofs]
      refine hB (w + v) (fun i => ?_) ν
      have h1 := hwR i
      have h2 := hv i
      rw [Pi.add_apply]
      exact (abs_add_le _ _).trans (by omega)
    have hgw : σ = 1 ∨ GoodAt V (ofs z w) h := hg.imp id fun hg => hg w hw ⟨y, e, hPy⟩
    show btilTG h V' (ofs z' (w ∘ σ.symm)) (RetainedSmallField.SignedPerm.ptsP (dirP σ) x)
      (Btil V' (ofs z' (w ∘ σ.symm)) h (RetainedSmallField.SignedPerm.ptsP (dirP σ) x) B') (σ μ) z' = _
    rw [Btil_agreeP hVs h le_rfl hD hD' hBs hgw x]
    have key := btilTG_corrP hVs h le_rfl hD hD' hgw x (Btil V (ofs z w) h x B) μ (-w)
      (fun i => by rw [Pi.neg_apply, abs_neg]; exact hw i)
    have e2 : w ∘ σ.symm + (-w) ∘ σ.symm = 0 := by funext i; exact add_neg_cancel _
    rw [ofs_ofs, ofs_ofs, e2, add_neg_cancel, ofs_zero, ofs_zero] at key
    exact key
  have hsmall : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((4 * h + 1 : ℕ) : ℤ)) → ∀ i, 2 * |w i| < (nn h m' k' n : ℤ) :=
    fun w hw i => by have := hw i; omega
  -- the bijection of the contributing coarse sites
  symm
  refine Finset.sum_bij_ne_zero (fun y hy hne => (hcorr _ (hnear y hne).choose_spec.1).1
      ⟨y, (hnear y hne).choose_spec.2, (Finset.mem_filter.1 hy).2⟩ |>.choose)
    (fun y hy hne => Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hcorr _ (hnear y hne).choose_spec.1).1
      ⟨y, (hnear y hne).choose_spec.2, (Finset.mem_filter.1 hy).2⟩).choose_spec.2⟩)
    (fun y₁ hy₁ hne₁ y₂ hy₂ hne₂ heq => ?_) (fun y' hy' hne' => ?_) (fun y hy hne => ?_)
  · -- injective
    set w₁ := (hnear y₁ hne₁).choose
    set w₂ := (hnear y₂ hne₂).choose
    have e₁ := ((hcorr _ (hnear y₁ hne₁).choose_spec.1).1 ⟨y₁, (hnear y₁ hne₁).choose_spec.2,
      (Finset.mem_filter.1 hy₁).2⟩).choose_spec.1
    have e₂ := ((hcorr _ (hnear y₂ hne₂).choose_spec.1).1 ⟨y₂, (hnear y₂ hne₂).choose_spec.2,
      (Finset.mem_filter.1 hy₂).2⟩).choose_spec.1
    rw [heq] at e₁
    have hw : w₁ = w₂ := σ.symm.surjective.injective_comp_right
      (ofs_inj_small z' (fun i => hsmall _ (hnear y₁ hne₁).choose_spec.1 (σ.symm i))
        (fun i => hsmall _ (hnear y₂ hne₂).choose_spec.1 (σ.symm i)) (e₁.symm.trans e₂))
    apply up_injective h m k n hk
    rw [(hnear y₁ hne₁).choose_spec.2, (hnear y₂ hne₂).choose_spec.2]
    exact congrArg (ofs z) hw
  · -- surjective onto the contributing sites
    obtain ⟨w', hw'', e'⟩ := hnear' y' hne'
    obtain ⟨w, rfl⟩ : ∃ w, w' = w ∘ σ.symm :=
      ⟨w' ∘ σ, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
    have hw : ∀ i, |w i| ≤ ((4 * h + 1 : ℕ) : ℤ) := σ.symm.surjective.forall.2 hw''
    obtain ⟨y, e, hPy⟩ := (hcorr w hw).2 ⟨y', e', (Finset.mem_filter.1 hy').2⟩
    have hty : t y ≠ 0 := by rw [← hterm y y' w hw hPy e e']; exact hne'
    refine ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hPy⟩, hty, ?_⟩
    have hw' := (hnear y hty).choose_spec
    have hww : (hnear y hty).choose = w := by
      have hsm : ∀ i, 2 * |w i| < (nn h m k n : ℤ) := fun i => by have := hw i; omega
      have hsm' : ∀ i, 2 * |(hnear y hty).choose i| < (nn h m k n : ℤ) := fun i => by
        have := hw'.1 i; omega
      exact ofs_inj_small z hsm' hsm (hw'.2.symm.trans e)
    have e₁ := ((hcorr _ (hnear y hty).choose_spec.1).1 ⟨y, (hnear y hty).choose_spec.2, hPy⟩).choose_spec.1
    apply up_injective h m' k' n hk'
    rw [e₁, e', hww]
  · -- the terms agree
    have e₁ := ((hcorr _ (hnear y hne).choose_spec.1).1 ⟨y, (hnear y hne).choose_spec.2,
      (Finset.mem_filter.1 hy).2⟩).choose_spec.1
    exact (hterm y _ _ (hnear y hne).choose_spec.1 (Finset.mem_filter.1 hy).2 (hnear y hne).choose_spec.2 e₁).symm

end Op

end GridMaps
end CoreLean
