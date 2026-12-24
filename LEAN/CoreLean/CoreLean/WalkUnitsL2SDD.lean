/-
`lem:walk-units`(iv) for `g𝒟𝒟'Fλ`, two differences of either kind on the result, on the blocks of `ptsQ2` of the given
sequence (BALABAN_CORE.tex), from `L2_DDF` by `S_level_L2g`.

* `lift_sh`, `hW_sh`, `hW_sh2`, `hW_second_sh`: the mixed second differences of `h_□` along two bonds, by `pu_second`;
* `gauge_DDF`: the transfer of `𝒟𝒟'F` under the gauge transformation at a site whose neighbour lies in the domain;
* `DDF_zero`: `𝒟𝒟'F` vanishes on the blocks outside `ptsB2`;
* `KDDF`, `units_iv_DDF`: `‖𝒟𝒟'Fμ‖_{2,Δ(y)} ≤ Σ_{z ∈ ptsQ} K_{DDF}e^{-(7/8)δd(y, z)}ν_z` for `y ∈ ptsQ2`.
-/
module

public import CoreLean.WalkUnitsL2SW2
public import CoreLean.WalkPts2

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "E4" => Fin 4 → ℝ

section HMixed

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)

/-- The step of `sh b κ` in the coordinates: `±a₀e_κ`. -/
def vsh (S : SeqDom) (b : Bool) (κ : Fin 4) : E4 :=
  if b then eta S.L S.k • Pi.single κ (1 : ℝ) else -(eta S.L S.k • Pi.single κ (1 : ℝ))

lemma norm_vsh_le (b : Bool) (κ : Fin 4) : ‖vsh S b κ‖ ≤ eta S.L S.k := by
  have heta := eta_pos (k := S.k) S.Lpos
  cases b
  · simp only [vsh, Bool.false_eq_true, ite_false, norm_neg]; exact norm_smul_single_le _ heta.le κ
  · simp only [vsh, ite_true]; exact norm_smul_single_le _ heta.le κ

/-- **The point of `x + sh b κ`** is that of `x` plus `±a₀e_κ`, up to a period. -/
lemma lift_sh (x : Site (SequenceAverages.N0 S)) (b : Bool) (κ : Fin 4) :
    ∃ w : E4, (∀ ν, ∃ m : ℤ, w ν = m * ellT S.L S.mT) ∧ lift S (x + sh b κ) = lift S x + vsh S b κ + w := by
  cases b
  · obtain ⟨w, hw, he⟩ := lift_add_unit (x - unit _ κ) κ
    rw [sub_add_cancel] at he
    refine ⟨-w, fun ν => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := hw ν
      exact ⟨-m, by simp [hm]⟩
    · have e : x + sh (n := SequenceAverages.N0 S) false κ = x - unit _ κ := by simp only [sh]; simp [sub_eq_add_neg]
      rw [e, he]
      simp only [vsh, Bool.false_eq_true, ite_false]
      abel
  · obtain ⟨w, hw, he⟩ := lift_add_unit x κ
    refine ⟨w, hw, ?_⟩
    have e : x + sh (n := SequenceAverages.N0 S) true κ = x + unit _ κ := by simp only [sh]; simp
    rw [e, he]
    simp only [vsh, ite_true]

lemma hW_sh (q : (WalkBridge.toScales S hM hR).Idx) (x : Site (SequenceAverages.N0 S)) (b : Bool) (κ : Fin 4) :
    hW S hM hR q (x + sh b κ) = (WalkBridge.toDomains S hM hR).hpu q (lift S x + vsh S b κ) := by
  obtain ⟨w, hw, he⟩ := lift_sh x b κ
  simp only [hW]
  rw [he]
  exact hpu_periodic _ q _ w hw

lemma hW_sh2 (q : (WalkBridge.toScales S hM hR).Idx) (x : Site (SequenceAverages.N0 S)) (b : Bool) (κ : Fin 4)
    (b' : Bool) (ν : Fin 4) :
    hW S hM hR q (x + sh b κ + sh b' ν) =
      (WalkBridge.toDomains S hM hR).hpu q (lift S x + vsh S b κ + vsh S b' ν) := by
  obtain ⟨w, hw, he⟩ := lift_sh x b κ
  obtain ⟨w', hw', he'⟩ := lift_sh (x + sh b κ) b' ν
  simp only [hW]
  rw [he', he]
  have e : lift S x + vsh S b κ + w + vsh S b' ν + w' = lift S x + vsh S b κ + vsh S b' ν + (w + w') := by abel
  rw [e]
  refine hpu_periodic _ q _ (w + w') fun μ => ?_
  obtain ⟨m, hm⟩ := hw μ
  obtain ⟨m', hm'⟩ := hw' μ
  refine ⟨m + m', ?_⟩
  show (w + w') μ = ((m + m' : ℤ) : ℝ) * ellT S.L S.mT
  simp only [Pi.add_apply, hm, hm']
  push_cast
  ring

/-- **The mixed second differences of `h_□` along two bonds**:
`|h_□(x + s + s') - h_□(x + s) - h_□(x + s') + h_□(x)| ≤ K₂a₀²/(Ma_j)²`. -/
lemma hW_second_sh {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (q : (WalkBridge.toScales S hM hR).Idx) (x : Site (SequenceAverages.N0 S)) (b : Bool) (κ : Fin 4)
    (b' : Bool) (ν : Fin 4) :
    |hW S hM hR q (x + sh b κ + sh b' ν) - hW S hM hR q (x + sh b κ) - hW S hM hR q (x + sh b' ν) +
        hW S hM hR q x| ≤
      (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 / (WalkBridge.toScales S hM hR).s q.1 ^ 2 := by
  rw [hW_sh2 hM hR q x b κ b' ν, hW_sh hM hR q x b κ, hW_sh hM hR q x b' ν]
  have h := (WalkBridge.toDomains S hM hR).pu_second hC10 hC1 hC20 hC2 q (x := lift S x) (Set.mem_univ _)
    (norm_vsh_le (S := S) b κ) (norm_vsh_le (S := S) b' ν)
  simp only [hW] at h ⊢
  exact h

end HMixed

section Gauge

variable [NeZero N] {T : SeqDom}
/-- **`𝒟𝒟'F` at `𝐔` is `𝒟𝒟'F` at `V` conjugated by `u`** at a site `x` with `x, x + sh b κ` in the Dirichlet domain. -/
theorem gauge_DDF (ΩD : Set (Site (SequenceAverages.N0 T))) (U V : Config N (SequenceAverages.N0 T))
    (u : Site (SequenceAverages.N0 T) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hGp : Gp' T.toDomSeq U (Wf T U) ΩD = SFCov.AdL0 T u * Gp' T.toDomSeq V (Wf T V) ΩD * SFCov.AdL0 T (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD T ΩD → U μ z = V.gauge u μ z)
    (h : Site (SequenceAverages.N0 T) → ℝ) (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    {x : Site (SequenceAverages.N0 T)} (hxD : x ∈ ΩD) (hxD' : x + sh b κ ∈ ΩD)
    (lam : Site (SequenceAverages.N0 T) → Mat) :
    hs (Dd b U κ (Dd b' U ν (FL T U (Wf T U) ΩD h lam)) x) =
      hs (Dd b V κ (Dd b' V ν (FL T V (Wf T V) ΩD h (SFCov.AdL0 T (fun x => (u x)⁻¹) lam))) x) := by
  have hF := FL_gauge ΩD U V u hGp h lam
  set W := FL T V (Wf T V) ΩD h (SFCov.AdL0 T (fun x => (u x)⁻¹) lam)
  have hin : ∀ p, p ∈ ΩD → Dd b' U ν (FL T U (Wf T U) ΩD h lam) p = Ad (u p) (Dd b' V ν W p) := fun p hp => by
    rw [hF, SFCov.AdL0_apply]
    exact Dd_gauge_at b' U V u ν p (hbond ν p (mem_nearD_of_mem hp)) (hbond ν _ (CoreLean.SFBounds.sub_unit_mem_nearD hp ν)) W
  have hcong : Dd b U κ (Dd b' U ν (FL T U (Wf T U) ΩD h lam)) x =
      Dd b U κ (fun p => Ad (u p) (Dd b' V ν W p)) x :=
    Dd_congr_at b U κ (hin x hxD) (hin _ hxD')
  rw [hcong, Dd_gauge_at b U V u κ x (hbond κ x (mem_nearD_of_mem hxD)) (hbond κ _ (CoreLean.SFBounds.sub_unit_mem_nearD hxD κ)),
    hs_Ad_unitary (hu x)]

end Gauge

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM)

/-- **`𝒟𝒟'F` vanishes on the blocks outside `ptsB2`.** -/
lemma DDF_zero [NeZero N] (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    (μ : Site (SequenceAverages.N0 S) → Mat) {y : Bp S} (hy : y ∉ ptsB2 hM hR q) (b : Bool) (κ : Fin 4)
    (b' : Bool) (ν : Fin 4) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1) :
    Dd b U κ (Dd b' U ν (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ)) x = 0 := by
  set F := Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ
  have hF0 : ∀ w, Blocks.dinf w x ≤ 2 → F w = 0 := fun w hw =>
    Ffac_zero hM hR hme heM U q μ (hW_zero_of_not_ptsB2 hM hR q hy hx hw)
  have h1 : ∀ p, Blocks.dinf p x ≤ 1 → Dd b' U ν F p = 0 := fun p hp => by
    have e0 : Dd b' U ν F p = Dd b' U ν (0 : Site (SequenceAverages.N0 S) → Mat) p := by
      refine Dd_congr_at b' U ν (hF0 p (hp.trans (by norm_num))) (hF0 _ ?_)
      exact (Blocks.dinf_triangle _ p x).trans (by have := dinf_sh_le b' ν p; omega)
    rw [e0]
    cases b'
    · simp [Dd_false, Dbw, Ad]
    · simp [Dd_true, Dfw, Ad]
  have e1 : Dd b U κ (Dd b' U ν F) x = Dd b U κ (0 : Site (SequenceAverages.N0 S) → Mat) x :=
    Dd_congr_at b U κ (h1 x (by rw [dinf_self'' S x]; omega)) (h1 _ (dinf_sh_le b κ x))
  rw [e1]
  cases b
  · simp [Dd_false, Dbw, Ad]
  · simp [Dd_true, Dfw, Ad]

/-- The constant of `𝒟𝒟'F` in the block `L²` norms. -/
def KDDF (T : SeqDom) (S : SeqDom) (N : ℕ) (δ C1 C2 : ℝ) : ℝ :=
  K2s T N δ + Real.exp (2 * δ) * (Csc T N * Real.exp (2 * δ)) *
    (24 * S.L * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) +
      (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM)
/-- **`lem:walk-units`(iv), `𝒟𝒟'F` on the blocks of `ptsQ2`**, differences of either kinds. -/
theorem units_iv_DDF [NeZero N] {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (b : Bool) (ρ : Fin 4) (b' : Bool) (ν : Fin 4)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ2 hM hR (q := q))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν' : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν' z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q),
      Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν' z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y,
        hs2 (Dd b U ρ (Dd b' U ν (FU hM hR hq hme heM U μ)) x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), KDDF (cubeT hM hR hq hme heM) S N δ C1 C2 *
        (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν' z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set V := cfgX (truncD T ΩD B)
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  set m2 := mh2 hM hR (q := q) C1 C2
  set FV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) := FL T V (Wf T V) ΩD h
  have hδ := H.hδ0
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1 := fun μ z =>
    hW_first hM hR hC10 hC1 q z μ
  have hm2 : ∀ z, |h (z + sh b ρ + sh b' ν) - h (z + sh b ρ) - h (z + sh b' ν) + h z| ≤ m2 := fun z =>
    hW_second_sh hM hR hC10 hC1 hC20 hC2 q z b ρ b' ν
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hm2 y)
  have hCs : (0 : ℝ) ≤ Csc T N := by unfold Csc; positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast (show 1 ≤ S.L by have := S.three_le_L; omega)
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hhD : ∀ z, h z ≠ 0 → z ∈ ΩD := fun z hz => hW_mem_cubeD hM hR hq hme heM hz
  have hyS : y ∈ detB S.toDomSeq := (Finset.mem_filter.1 hy).1
  obtain ⟨hyT, hscy⟩ := ptsQ2_T hM hR hq hme heM hM3 hy
  have hsy := ptsQ2_scale hM hR hq hM3 hy
  have hK2 : 0 ≤ K2s T N δ := add_nonneg (K2L_nonneg T N hδ.le) (K2Lb_nonneg T N hδ.le)
  have hK : 0 ≤ KDDF T S N δ C1 C2 := by unfold KDDF; positivity
  refine S_level_L2g hM hR hq hme heM u hu (ptsQ hM hR (q := q))
    (DdL b U ρ ∘ₗ DdL b' U ν ∘ₗ FU hM hR hq hme heM U) (DdL b V ρ ∘ₗ DdL b' V ν ∘ₗ FV) hK
    (by positivity : (0 : ℝ) ≤ 7 / 8 * δ)
    (fun μ' x hx => ?_) (fun x _ l l' hll => ?_) (fun z hz l hl => ?_) μ ν' hν0 hν
  · -- the gauge transformation
    have hbx : bc S.toDomSeq x = y := bc_of_mem_blk S.toDomSeq hyS hx
    have hxD : x ∈ ΩD := ptsQ2_mem_cubeD hM hR hq hme heM hM3 hy hbx
    have hxD' : x + sh b ρ ∈ ΩD := ptsQ2_nbr_mem_cubeD hM hR hq hme heM hM3 hy hbx (dinf_sh_le b ρ x)
    have hg := gauge_DDF (T := T) ΩD U V u hu hGp hbond h b ρ b' ν hxD hxD' μ'
    show hs2 (Dd b U ρ (Dd b' U ν (FU hM hR hq hme heM U μ')) x) =
      hs2 (Dd b V ρ (Dd b' V ν (FV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ'))) x)
    rw [← hs_sq, ← hs_sq]
    exact congrArg (· ^ 2) hg
  · -- the locality
    have hm : hmul h l = hmul h l' := by
      funext z
      by_cases hz : h z = 0
      · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
      · have : l z = l' z := hll z (bc_mem_ptsQ_of_near hM hR (by rw [dinf_self'' S z]; omega) hz)
        simp only [hmul, this]
    show Dd b V ρ (Dd b' V ν (FV l)) x = Dd b V ρ (Dd b' V ν (FV l')) x
    exact congrArg (fun w => Dd b V ρ (Dd b' V ν (hmul h (Gp' T.toDomSeq V (Wf T V) ΩD w))) x) hm
  · -- the frame bound
    obtain ⟨hzT, hscz⟩ := ptsQ_T hM hR hq hme heM hM3 hz
    have hsz := ptsQ_scale hM hR hq hM3 hz
    have hlT : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0 := fun x' hx' => by
      rw [hscz] at hx'; exact hl x' hx'
    have hgs : ∀ x, x ∉ Blk T.toDomSeq (T.toDomSeq.sc y) y → indB S.toDomSeq y x = 0 := fun x hx => by
      rw [hscy] at hx; simp only [indB]; exact if_neg hx
    have hgb : ∀ x, |indB S.toDomSeq y x| ≤ 1 := fun x => by simp only [indB]; split_ifs <;> simp
    have hb := L2_DDF H h hh1 hm1 b ρ b' ν hm2 hyT hzT (indB S.toDomSeq y) zero_le_one hgs hgb hlT
    rw [hscy, hscz] at hb
    refine le_trans (le_of_eq (congrArg Real.sqrt
      (hmul_indB S.toDomSeq y ((DdL b V ρ ∘ₗ DdL b' V ν ∘ₗ FV) l)).symm)) (hb.trans ?_)
    set jy := (S.toDomSeq).sc y
    set jz := (S.toDomSeq).sc z
    have hm1z : m1 * (S.L : ℝ) ^ jz ≤ (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM :=
      mh1_le hM hR q C1 hsz.2
    have hm2z : m2 * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) ≤
        (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM := mh2_le hM hR q C1 C2 hC20 le_rfl
    have hpp : (S.L : ℝ) ^ jy * (S.L : ℝ) ^ jz ≤ (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
    have hm2' : m2 * ((S.L : ℝ) ^ jy * (S.L : ℝ) ^ jz) ≤
        (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM :=
      (mul_le_mul_of_nonneg_left hpp hm20).trans hm2z
    have hC : K2s T N δ + (24 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) * Real.exp (2 * δ) *
        (Csc T N * Real.exp (2 * δ) * (S.L : ℝ) ^ jz) ≤ KDDF T S N δ C1 C2 := by
      unfold KDDF
      have e : (24 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) * Real.exp (2 * δ) *
          (Csc T N * Real.exp (2 * δ) * (S.L : ℝ) ^ jz) =
          Real.exp (2 * δ) * (Csc T N * Real.exp (2 * δ)) *
            (24 * S.L * (m1 * (S.L : ℝ) ^ jz) + m2 * ((S.L : ℝ) ^ jy * (S.L : ℝ) ^ jz)) := by ring
      rw [e]
      have hP : 0 ≤ Real.exp (2 * δ) * (Csc T N * Real.exp (2 * δ)) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hm1z (by positivity : (0 : ℝ) ≤ 24 * S.L)
      have := mul_le_mul_of_nonneg_left (add_le_add h1 hm2') hP
      linarith
    have hX : 0 ≤ Real.exp (-(7 / 8 * δ * T.dF y z)) * Real.sqrt (∑ x, hs2 (l x)) := by positivity
    calc 1 * Real.exp (-(7 / 8 * δ * T.dF y z)) *
          (K2s T N δ + (24 * T.L * m1 + m2 * (T.L : ℝ) ^ jy) * Real.exp (2 * δ) *
            (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ jz)) * Real.sqrt (∑ x, hs2 (l x))
        = (K2s T N δ + (24 * T.L * m1 + m2 * (S.L : ℝ) ^ jy) * Real.exp (2 * δ) *
            (Csc T N * Real.exp (2 * δ) * (S.L : ℝ) ^ jz)) *
            (Real.exp (-(7 / 8 * δ * T.dF y z)) * Real.sqrt (∑ x, hs2 (l x))) := by ring
      _ ≤ KDDF T S N δ C1 C2 * (Real.exp (-(7 / 8 * δ * T.dF y z)) * Real.sqrt (∑ x, hs2 (l x))) :=
          mul_le_mul_of_nonneg_right hC hX

end WalkLocal
end CoreLean

end
