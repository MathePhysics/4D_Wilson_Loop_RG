module

public import CoreLean.WilsonLoop.Core.SiteDistanceBoundary
public import CoreLean.WilsonLoop.Core.SiteRoom
public import CoreLean.WilsonLoop.Core.SourceNumbers

/-!
# The sizes of the comparison on the reading set

Core, the proof of `prop:third-configuration` with `eq:excess-room`: the averages of the third configuration differ from those of the second one by at most `β2^{-(n-m)}ρ_{0,m}` in the layer `m` of the label, and in the components by a further multiple of `ε_n`. This file gives the size of the comparison at a site, which dominates these bounds with the decay
of the fields, and its bounds.

* `OperationFamily.rowBound`, `OperationFamily.siteBound`: the bound of the averages, and the size at a site.
* `forSmall_radiusKernel`: the kernel moves the profile of the radii of every sequence.
* `forSmall_siteBound`: the size dominates the bounds of the averages, and it is a small multiple of the radius at a site of the reading set.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- The layer of a site and of the point of its block in a finer sequence are the same. -/
theorem DomainSeq.sc_bc_of_Ω_subset {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R') (h : ∀ i, D'.Ω i ⊆ D.Ω i) (x : Site S.size) :
    D.toDomSeq.sc (SmallFieldBlocks.bc D'.toDomSeq x) = D.toDomSeq.sc x := by
  obtain ⟨i, hi⟩ : ∃ i, i = D'.toDomSeq.sc x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = SmallFieldBlocks.bc D'.toDomSeq x := ⟨_, rfl⟩
  have hik : i ≤ S.k := hi ▸ D'.toDomSeq.sc_le x
  have hyc : y = Blocks.cen S.L i x := by rw [hy, hi]; rfl
  have hx : x ∈ D.Ω i := h i (hi ▸ D'.toDomSeq.mem_sc x)
  have hyi : y ∈ D.Ω i := h i (by
    have k := D'.toDomSeq.mem_sc y
    rw [hy, SmallFieldBlocks.sc_bc, ← hi, ← hy] at k
    exact k)
  have hiff (m : ℕ) : x ∈ D.Ω m ↔ y ∈ D.Ω m := by
    rcases le_or_gt m i with hm | hm
    · exact ⟨fun _ ↦ D.Ω_anti hm hyi, fun _ ↦ D.Ω_anti hm hx⟩
    rcases le_or_gt m S.k with hmk | hmk
    · have hu : (S.cells i hik).IsUnion (D.Ω m) := (D.isUnion_cells hmk).of_dvd (pow_dvd_pow _ hm.le)
      rw [hu.mem_iff_centre x, Scales.centre_cubeOf_cells, hyc]
    · rw [D.Ω_eq_empty _ hmk]
      exact iff_of_false (notMem_empty _) (notMem_empty _)
  rw [← hy]
  refine le_antisymm ?_ ?_
  · exact (D.toDomSeq.mem_iff x _).1 ((hiff _).2 (D.toDomSeq.mem_sc y))
  · exact (D.toDomSeq.mem_iff y _).1 ((hiff _).1 (D.toDomSeq.mem_sc x))

namespace OperationFamily

variable (S : OperationFamily G K T f c ϖ a C n)

/-- The profile `2^{-(n-m)}ρ_{0,m}` at a site of the layer `m` of the label (Core, `eq:boundary-field-condition`, `eq:excess-profile`). -/
def labelProfile (x : Site C.size) : ℝ := 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x)

open scoped Classical in
/-- **The bound of the averages at a bond with the first end `z`** (Core, the proof of `prop:third-configuration`): `β2^{-(n-m)}ρ_{0,m}` in the layer `m` of the label, and a further `Dε_n` in the components. -/
def rowBound (β D : ℝ) (z : Site C.size) : ℝ := β * S.labelProfile z + if z ∈ S.ξ.region then D * a.ε S.n else 0

/-- **The size of the comparison at a site** (Core, `eq:chain-excess`), for fields which decay with the rate `δ`. -/
def siteBound (δ β D : ℝ) (x : Site C.size) : ℝ := 4 * (β * S.labelProfile x) + 16 * Real.exp (2 * δ) * (D * (a.ε S.n / S.Φ.ρ.ρ₀ S.n * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x))

end OperationFamily

open OperationFamily

/-- **The kernel moves the profile of the radii** of every sequence of domains (Core, `lem:move-sources`(i)). -/
theorem forSmall_radiusKernel (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ ∀ {e R : ℕ} {he : e ≤ C.mT} [NeZero R] (D : DomainSeq C.toScales e he R) {δ : ℝ}, 0 ≤ δ → Real.log 4 ≤ δ * (R * (C.L : ℝ) ^ e) →
    ∀ x y, D.toDomSeq.sc x ≤ S.n → D.toDomSeq.sc y ≤ S.n → ∀ d, D.siteDist x y ≤ d →
      Real.exp (-δ * d) * (2⁻¹ ^ (S.n - D.toDomSeq.sc y) * S.Φ.ρ.ρ₀ (D.toDomSeq.sc y)) ≤ 4 * (2⁻¹ ^ (S.n - D.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (D.toDomSeq.sc x)) := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hf₀ : 0 < f := one_pos.trans_le hf
  refine (forSmall_outerLayerDecay T (by linarith only [h₁, h₂]) hf₀).mono fun a C h n S _ _ _ e R he _ D δ hδ hlog x y hx hy d hd ↦ ?_
  have hn : n ≤ C.k := S.ℓ.ord_le
  have hρ (i : ℕ) (hi : i ≤ n) : S.Φ.ρ.ρ₀ i = a.α₀ i / f := by
    rw [S.hρ]
    change a.α₀ (min i C.k) / f = a.α₀ i / f
    rw [min_eq_left (hi.trans hn)]
  rw [hρ _ hx, hρ _ hy]
  exact h D hδ hlog hn x y hx hy d hd

/-- The thresholds of an operation with small couplings are positive. -/
theorem forSmall_threshold_pos (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ a _ n} _ ↦ 0 < a.ε n := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  exact (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C h n S _ _ _ ↦ (h.1 n S.ℓ.ord_le).2.2.1

/-- **The size of the comparison** (Core, `eq:chain-excess`, `eq:excess-room`), for small couplings: the bounds of the averages and the size are at most any number `τ` which is chosen before the couplings; the size dominates the bounds of the averages with the decay of the fields, it changes by at most a constant factor at the
neighbouring sites, and on the reading set it is at most `5β` times the radius at the site. -/
theorem forSmall_siteBound (B : OperationBase G) {δ : ℝ} (hδ : 0 < δ) {β D τ : OperationConstants G B → ℝ} (hβ : ∀ K, 0 < β K) (hD : ∀ K, 0 < D K) (hτ : ∀ K, 0 < τ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ (∀ z, S.rowBound (β K) (D K) z ≤ τ K) ∧ ∀ x : Site C.size,
    0 < S.siteBound δ (β K) (D K) x ∧ S.siteBound δ (β K) (D K) x ≤ τ K ∧ (∀ z, S.rowBound (β K) (D K) z ≤ S.siteBound δ (β K) (D K) x * Real.exp (δ * S.common.siteDist (SmallFieldBlocks.bc S.common.toDomSeq x) z)) ∧
      (∀ μ, S.siteBound δ (β K) (D K) (x - unit _ μ) ≤ 4 * Real.exp (δ * (4 * C.L)) * S.siteBound δ (β K) (D K) x) ∧ (x ∈ S.A.outerReadingSet → S.siteBound δ (β K) (D K) x ≤ 5 * β K * S.siteRadius x) := by
  obtain ⟨E, hE⟩ : ∃ E : OperationConstants G B → ℝ, ∀ K, E K = 16 * Real.exp (2 * δ) * D K := ⟨_, fun _ ↦ rfl⟩
  have hE₀ (K : OperationConstants G B) : 0 < E K := by
    rw [hE]
    exact mul_pos (by positivity) (hD K)
  have hDE (K : OperationConstants G B) : D K ≤ E K := by
    rw [hE]
    have h : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith only [hδ])
    exact le_mul_of_one_le_left (hD K).le (by linarith only [h])
  refine ((((forSmall_radiusKernel B).and (forSmall_threshold_pos B)).and (forSmall_constants B (Real.log 4 / δ) one_pos)).and ((forSmall_sizes B (δ := fun K ↦ τ K / (4 * β K + E K)) fun K ↦ div_pos (hτ K) (add_pos (mul_pos four_pos (hβ K)) (hE₀ K))).and
    (forSmall_operationCouplings B (τ := fun K ↦ β K / E K) fun K ↦ div_pos (hβ K) (hE₀ K)))).mono fun {K _ _ _ _ a C n} S ⟨⟨⟨hker, hε₀⟩, _, hϱ, _⟩, ⟨_, hεn, hsz⟩, hc₁, hc₂, hmono⟩ ↦ ?_
  have hβ₀ := hβ K
  have hD₀ := hD K
  have hEK := hE₀ K
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hρ (i : ℕ) (hi : i ≤ n) : 0 < S.Φ.ρ.ρ₀ i := (hsz i hi).1.1
  have hρn : 0 < S.Φ.ρ.ρ₀ n := hρ n le_rfl
  have hε : 0 ≤ a.ε n := hε₀.le
  -- the two sequences
  have hsub (i : ℕ) : S.common.Ω i ⊆ (S.A.h𝒳.chainNewSeq S.A.hL).Ω i :=
    ((S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).Ω_subset i).trans ((S.A.h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i))
  have hdist (x z : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).siteDist x z ≤ S.common.siteDist x z := DomainSeq.siteDist_le_of_Ω_subset (D := S.A.h𝒳.chainNewSeq S.A.hL) hsub x z
  have hscn (z : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc z ≤ n := by
    by_contra h
    have h' : z ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω (n + 1) := (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).1 (((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff z (n + 1)).2 (by omega))
    rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)] at h'
    exact notMem_empty z h'
  have hsubl (i : ℕ) : S.common.Ω i ⊆ S.ℓ.toDomainSeq.Ω i := (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).Ω_subset i
  have hdistl (x z : Site C.size) : S.ℓ.toDomainSeq.siteDist x z ≤ S.common.siteDist x z := DomainSeq.siteDist_le_of_Ω_subset (D := S.ℓ.toDomainSeq) hsubl x z
  have hscl (z : Site C.size) : S.ℓ.toDomainSeq.toDomSeq.sc z ≤ n := S.ℓ.sc_le z
  have hlog₁ : Real.log 4 ≤ δ * ((27 : ℕ) * (C.L : ℝ) ^ K.eMc) := by
    have h : Real.log 4 ≤ δ * (C.L : ℝ) ^ K.eMc := by
      rw [div_le_iff₀' hδ, ← S.hCL] at hϱ
      exact hϱ
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have heMc : S.A.𝔫.toBoundaryParams.eMc = K.eMc := by rw [S.h𝔫]; exact S.hmin.eMc_eq
  have hlogn : Real.log 4 ≤ δ * ((27 : ℕ) * (C.L : ℝ) ^ C.eM) := hlog₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (heMc ▸ S.A.𝔫.toBoundaryParams.eMc_le_eM)) (by norm_num)) hδ.le)
  -- the two profiles
  have hP₀ (z : Site C.size) : 0 < S.labelProfile z := mul_pos (by positivity) (hρ _ (hscl z))
  have hl₀ (z : Site C.size) : 0 < S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z := mul_pos (by positivity) (hρ _ (hscn z))
  have hkerP {x z : Site C.size} {d : ℝ} (hd : S.common.siteDist x z ≤ d) : S.labelProfile z ≤ Real.exp (δ * d) * (4 * S.labelProfile x) := by
    have h := hker S.ℓ.toDomainSeq hδ.le hlogn x z (hscl x) (hscl z) d ((hdistl x z).trans hd)
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (δ * d)).le
    rwa [← mul_assoc, ← Real.exp_add, show δ * d + -δ * d = 0 by ring, Real.exp_zero, one_mul] at h'
  have hkerl {x z : Site C.size} {d : ℝ} (hd : S.common.siteDist x z ≤ d) : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z ≤ Real.exp (δ * d) * (4 * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x) := by
    have h := hker (S.A.h𝒳.chainNewSeq S.A.hL) hδ.le hlogn x z (hscn x) (hscn z) d ((hdist x z).trans hd)
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (δ * d)).le
    rwa [← mul_assoc, ← Real.exp_add, show δ * d + -δ * d = 0 by ring, Real.exp_zero, one_mul] at h'
  have hPn (z : Site C.size) : S.labelProfile z ≤ S.Φ.ρ.ρ₀ n := (mul_le_of_le_one_left (hρ _ (hscl z)).le (pow_le_one₀ (by norm_num) (by norm_num))).trans (hmono _ _ (hscl z) le_rfl)
  have hln (z : Site C.size) : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z ≤ S.Φ.ρ.ρ₀ n := (mul_le_of_le_one_left (hρ _ (hscn z)).le (pow_le_one₀ (by norm_num) (by norm_num))).trans (hmono _ _ (hscn z) le_rfl)
  have hκ (x : Site C.size) : S.siteBound δ (β K) (D K) x = 4 * (β K * S.labelProfile x) + E K * (a.ε n / S.Φ.ρ.ρ₀ n * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x) := by
    rw [siteBound, hE]
    ring
  have hq : 0 ≤ a.ε n / S.Φ.ρ.ρ₀ n := div_nonneg hε hρn.le
  -- the bound by the size of the radii
  have hτ₁ : 4 * β K * S.Φ.ρ.ρ₀ n + E K * a.ε n ≤ τ K := by
    have h₁ := mul_le_mul_of_nonneg_left (hsz n le_rfl).1.2 (mul_pos four_pos hβ₀).le
    have h₂ := mul_le_mul_of_nonneg_left hεn hEK.le
    refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
    rw [← add_mul, mul_div_cancel₀ _ (add_pos (mul_pos four_pos hβ₀) hEK).ne']
  refine ⟨fun z ↦ ?_, fun x ↦ ⟨?_, ?_, fun z ↦ ?_, fun μ ↦ ?_, fun hx ↦ ?_⟩⟩
  · -- the averages
    refine le_trans ?_ hτ₁
    rw [rowBound]
    have h₁ : β K * S.labelProfile z ≤ 4 * β K * S.Φ.ρ.ρ₀ n := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hPn z) hβ₀.le).trans (le_mul_of_one_le_left (mul_pos hβ₀ hρn).le (by norm_num))
    refine add_le_add h₁ ?_
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hDE K) hε
    · exact mul_nonneg hEK.le hε
  · rw [hκ]
    exact add_pos_of_pos_of_nonneg (mul_pos four_pos (mul_pos hβ₀ (hP₀ x))) (mul_nonneg hEK.le (mul_nonneg hq (hl₀ x).le))
  · refine le_trans ?_ hτ₁
    rw [hκ, ← mul_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_left (hPn x) (mul_pos four_pos hβ₀).le) (mul_le_mul_of_nonneg_left ?_ hEK.le)
    exact (mul_le_mul_of_nonneg_left (hln x) hq).trans (div_mul_cancel₀ _ hρn.ne').le
  · -- the domination of the averages
    obtain ⟨y, hy⟩ : ∃ y, y = SmallFieldBlocks.bc S.common.toDomSeq x := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = Real.exp (δ * S.common.siteDist y z) := ⟨_, rfl⟩
    have hw₀ : 0 < w := hw ▸ Real.exp_pos _
    rw [← hy, ← hw]
    have hPy : S.labelProfile y = S.labelProfile x := by
      rw [labelProfile, labelProfile, hy, DomainSeq.sc_bc_of_Ω_subset (D := S.ℓ.toDomainSeq) (D' := S.common) hsubl x]
    have h₁ : S.labelProfile z ≤ w * (4 * S.labelProfile x) := hPy ▸ hw ▸ hkerP (x := y) (z := z) le_rfl
    have h₂ : (if z ∈ S.ξ.region then D K * a.ε n else 0) ≤ w * (E K * (a.ε n / S.Φ.ρ.ρ₀ n * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x)) := by
      split_ifs with hz
      · have k₁ : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z = S.Φ.ρ.ρ₀ n := S.A.h𝒳.layerProfile_of_mem S.A.hL hz
        have k₂ : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z ≤ w * (4 * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ y) := hw ▸ hkerl (x := y) (z := z) le_rfl
        have k₃ : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ y ≤ Real.exp (δ * 2) * (4 * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x) := hkerl (x := x) (z := y) (hy ▸ S.common.siteDist_bc_le x)
        calc D K * a.ε n = D K * (a.ε n / S.Φ.ρ.ρ₀ n * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z) := by rw [k₁, div_mul_cancel₀ _ hρn.ne']
          _ ≤ D K * (a.ε n / S.Φ.ρ.ρ₀ n * (w * (4 * (Real.exp (δ * 2) * (4 * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x))))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k₃ four_pos.le) hw₀.le)) hq) hD₀.le
          _ = w * (E K * (a.ε n / S.Φ.ρ.ρ₀ n * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x)) := by
              rw [hE, mul_comm δ 2]
              ring
      · exact mul_nonneg hw₀.le (mul_nonneg hEK.le (mul_nonneg hq (hl₀ x).le))
    rw [hκ, rowBound]
    calc β K * S.labelProfile z + (if z ∈ S.ξ.region then D K * a.ε n else 0) ≤ β K * (w * (4 * S.labelProfile x)) + w * (E K * (a.ε n / S.Φ.ρ.ρ₀ n * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x)) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ hβ₀.le) h₂
      _ = (4 * (β K * S.labelProfile x) + E K * (a.ε n / S.Φ.ρ.ρ₀ n * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x)) * w := by ring
  · -- the neighbouring sites
    have hfit : (1 + 1) * C.L ≤ 27 * C.L ^ S.A.𝔫.toBoundaryParams.eMc := Nat.mul_le_mul (by norm_num) ((pow_one C.L).symm.le.trans (Nat.pow_le_pow_right C.L_pos S.A.𝔫.one_le_eMc))
    have hd : S.common.siteDist x (x - unit _ μ) ≤ 4 * C.L := by
      have h := DomainSeq.siteDist_le_of_dinf_le S.common (c := 1) hfit (x := x) (y := x - unit _ μ) (by
        have k := dinf_add_unit (x - unit _ μ) μ
        rw [sub_add_cancel] at k
        exact k.trans ((Nat.one_le_pow _ _ C.L_pos).trans_eq (one_mul _).symm))
      rwa [Nat.cast_one, mul_one] at h
    have h₁ := hkerP hd
    have h₂ := hkerl hd
    rw [hκ, hκ]
    calc 4 * (β K * S.labelProfile (x - unit _ μ)) + E K * (a.ε n / S.Φ.ρ.ρ₀ n * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ (x - unit _ μ))
        ≤ 4 * (β K * (Real.exp (δ * (4 * C.L)) * (4 * S.labelProfile x))) + E K * (a.ε n / S.Φ.ρ.ρ₀ n * (Real.exp (δ * (4 * C.L)) * (4 * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x))) :=
          add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hβ₀.le) four_pos.le) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hq) hEK.le)
      _ = 4 * Real.exp (δ * (4 * C.L)) * (4 * (β K * S.labelProfile x) + E K * (a.ε n / S.Φ.ρ.ρ₀ n * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x)) := by ring
  · -- the reading set
    obtain ⟨l, hl⟩ : ∃ l, l = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
    have hln' : l ≤ n := hl ▸ S.ℓ.sc_le x
    have hρl := hρ l hln'
    rw [hκ, labelProfile, siteRadius, ← hl]
    split_ifs with hxr
    · -- in a component
      obtain ⟨X, hX, -⟩ := S.ξ.mem_region.1 hxr
      have h₁ := (hc₁ ⟨X, hX⟩ l (hl ▸ oldOrder_le_sc hx hxr) hln').1
      rw [S.A.h𝒳.layerProfile_of_mem S.A.hL hxr, div_mul_cancel₀ _ hρn.ne', one_mul]
      have h₂ : E K * a.ε n ≤ β K * S.Φ.ρ.ρ₀ l := by
        refine (mul_le_mul_of_nonneg_left h₁ hEK.le).trans (le_of_eq ?_)
        rw [← mul_assoc, mul_div_cancel₀ _ hEK.ne']
      have h₃ : 2⁻¹ ^ (S.n - l) * S.Φ.ρ.ρ₀ l ≤ S.Φ.ρ.ρ₀ l := mul_le_of_le_one_left hρl.le (pow_le_one₀ (by norm_num) (by norm_num))
      linarith only [h₂, mul_le_mul_of_nonneg_left h₃ hβ₀.le]
    · -- outside the components
      rw [Label.AreSmallOld.layerProfile, S.A.h𝒳.sc_chainNewSeq_of_notMem S.A.hL hxr, ← hl]
      have h₁ : E K * (a.ε n / S.Φ.ρ.ρ₀ n) ≤ β K := by
        have h := (hc₂ n le_rfl).2
        rw [← div_le_iff₀ hρn] at h
        exact (mul_le_mul_of_nonneg_left h hEK.le).trans (mul_div_cancel₀ _ hEK.ne').le
      have h₂ : 0 ≤ (2⁻¹ : ℝ) ^ (n - l) * S.Φ.ρ.ρ₀ l := mul_nonneg (by positivity) hρl.le
      have h₃ := mul_le_mul_of_nonneg_right h₁ h₂
      change 4 * (β K * (2⁻¹ ^ (n - l) * S.Φ.ρ.ρ₀ l)) + E K * (a.ε n / S.Φ.ρ.ρ₀ n * (2⁻¹ ^ (n - l) * S.Φ.ρ.ρ₀ l)) ≤ 5 * β K * (2⁻¹ ^ (n - l) * S.Φ.ρ.ρ₀ l)
      linarith only [h₃]

end CoreLean.WilsonLoop

end
