module

public import CoreLean.WilsonLoop.Core.TranslatedCubes
public import CoreLean.WilsonLoop.Core.WeightFormOnCube

/-!
# The weight of a component and the translates of a cube

Core, `BALABAN_CORE.tex`, the proof of `prop:lumped-real`, the kernels (K5): "Integrating the local bounds over translates and dividing by the cube volume preserves the squared norm. [...] This costs `C/T`." The form `⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩` is the form of a kernel with exponential decay, and
`sum_sub_le_of_translates` applies to it.

* `ActStep.weightForm_lower_of_translates`: the passage from the restrictions of a function to the translates of a cube of side `T` to the function.
-/

@[expose] public section

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))}

/-- **From the translates of a cube to a function, for the form of the components** (Core, the proof of `prop:lumped-real`, the kernels (K5)). Let `f` be a function on the bonds of the component `𝒳`, `T` the side of a cube, in units of `a₀`, and let the domain of the order `m + 1` of the sequence be empty. If the form at the restriction of `f` to every translate of the
cube is at least the sum of a function `g`, `g(0) = 0`, of its values, then the form at `f` is at least `Σ_b g(f(b)) - ε Σ_b ‖f(b)‖²` with `ε = C L^m/T`. -/
theorem weightForm_lower_of_translates (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {Ψ : A.outerI Sb → Quad (TT) N}
    {X : κc} (hΨ : ∀ ι, (A.outerω Sb ι).X ⊆ Yc X → Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι)) {T m : ℕ} (hT : 0 < T) (hTN : T ≤ SequenceAverages.N0 (TT)) (hm : (TT).Ω (m + 1) = ∅)
    (g : Mat → ℝ) (hg : g 0 = 0) {f : LBond (TT) → Mat} (hf : ∀ c, comp c ≠ X → f c = 0)
    (hloc : ∀ s : Site (SequenceAverages.N0 (TT)), ∑ c, g (if cm c - s ∈ Cubes.box 0 fun _ ↦ T then f c else 0) ≤ (A.weightForm Sb comp Yc Ψ fun c => if cm c - s ∈ Cubes.box 0 fun _ ↦ T then f c else 0).re) :
    ∑ c, g (f c) - countND F.RW * F.outerC (TT) CD * (32 * ((TT).L : ℝ) ^ m / (F.δI * T)) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) * ∑ c, ‖f c‖ ^ 2 ≤ (A.weightForm Sb comp Yc Ψ f).re := by
  have hI := F.δI_pos
  have hn₀ : ntr (0 : Mat) = 0 := by simp [ntr]
  obtain ⟨b, hb₀⟩ := A.outer_family hγr hSb
  have hb (X : κc) : IsWalkFamily G (dataKind (TT)) (dataKind (TT)) (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (F.outerC (TT) CD) 0 (F.δI / 2 / 2) (A.outerω Sb) b (A.stayK Sb comp Yc X) := (hb₀.restr_right_of _).restr_left _
  have hsz (h : LBond (TT) → Mat) {c} (hc : comp c = X) (ι) : ‖A.stayK Sb comp Yc (comp c) ι (Ψ ι) h c‖ ≤ 1 * termSize (A.outerω Sb) b (F.δI / 2 / 2) h ι c := by
    rw [one_mul]
    by_cases hX : (A.outerω Sb ι).X ⊆ Yc (comp c)
    · exact (hb (comp c)).norm_apply_le A.hRM ι (hΨ ι (hc ▸ hX)) h c
    · have h2 : restrBonds (∅ : Set (LBond (TT))) h = 0 := funext fun c' => by rw [restr_apply]; exact ite_eq_right (Set.notMem_empty _)
      have h1 : A.stayK Sb comp Yc (comp c) ι (Ψ ι) h c = 0 := by
        show restrBonds {c' | comp c' = comp c} (A.outerK Sb ι (Ψ ι) (restrBonds (if (A.outerω Sb ι).X ⊆ Yc (comp c) then {c' | comp c' = comp c} else ∅) h)) c = 0
        rw [ite_eq_right hX, h2, map_zero, map_zero]; rfl
      rw [h1, norm_zero]
      exact termSize_nonneg hb₀.b_nonneg ι c
  have hsum (h : LBond (TT) → Mat) {c} (hc : comp c = X) : Summable fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) h c :=
    Summable.of_norm_bounded ((hb₀.summable_termSize A.hsep (show 0 ≤ F.δI / 2 / 2 by linarith only [hI]) h c).mul_left 1) (hsz h hc)
  -- the pairing of two bonds
  obtain ⟨P, hP⟩ : ∃ P : LBond (TT) → LBond (TT) → Mat → Mat → ℝ, P = fun c c' y y' => if comp c = X then (ntr (y * ∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) (Pi.single c' y') c)).re else 0 := ⟨_, rfl⟩
  have hform {h : LBond (TT) → Mat} (hh : ∀ c, comp c ≠ X → h c = 0) : (A.weightForm Sb comp Yc Ψ h).re = ∑ c, ∑ c', P c c' (h c) (h c') := by
    unfold weightForm
    rw [Complex.re_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : comp c = X
    swap
    · rw [hh c hc, zero_mul, hn₀, Complex.zero_re, hP]
      exact (sum_eq_zero fun c' _ => ite_eq_right hc).symm
    have h1 : ∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) h c = ∑ c', ∑' ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) (Pi.single c' (h c')) c := by
      rw [← Summable.tsum_finsetSum fun c' _ => hsum _ hc]
      refine tsum_congr fun ι => ?_
      conv_lhs => rw [← Finset.univ_sum_single h, map_sum]
      exact Finset.sum_apply _ _ _
    rw [h1, mul_sum, ntr_sum, Complex.re_sum, hP]
    exact sum_congr rfl fun c' _ => (ite_eq_left hc).symm
  obtain ⟨K, hK⟩ : ∃ K, K = countND F.RW * F.outerC (TT) CD := ⟨_, rfl⟩
  have hK₀ : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (by unfold countND; positivity) (majorant_nonneg hb₀)
  have hbd (c c' : LBond (TT)) (y y' : Mat) : |P c c' y y'| ≤ K * Real.exp (-(F.δI / 2 / 2 * (TT).dF (cm c) (cm c'))) * (‖y‖ * ‖y'‖) := by
    by_cases hc : comp c = X
    swap
    · rw [hP]
      simp only [ite_eq_right hc, abs_zero]
      exact mul_nonneg (mul_nonneg hK₀ (Real.exp_pos _).le) (by positivity)
    have h1 := (hb (comp c)).norm_tsum_le_kernel A.hsep (show 0 ≤ F.δI / 2 / 2 by linarith only [hI]) zero_le_one c (hsum (Pi.single c' y') hc).hasSum (hsz _ hc)
    rw [sum_eq_single c' (fun c'' _ hc'' => by rw [Pi.single_eq_of_ne hc'', norm_zero, mul_zero]) (fun h => absurd (mem_univ _) h), Pi.single_eq_same, one_mul, ← hK] at h1
    rw [hP]
    simp only [ite_eq_left hc]
    refine ((Complex.abs_re_le_norm _).trans (norm_ntr_le_mul _ _)).trans ((mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (le_of_eq (by ring)))
  -- the share which is lost
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hLm : 0 < ((TT).L : ℝ) ^ m := pow_pos (by exact_mod_cast (TT).Lpos) _
  have hlost (c c' : LBond (TT)) : K * Real.exp (-(F.δI / 2 / 2 * (TT).dF (cm c) (cm c'))) * lostShare (Cubes.box 0 fun _ ↦ T) (cm c' - cm c) ≤
      K * (32 * ((TT).L : ℝ) ^ m / (F.δI * T)) * Real.exp (-(F.δI / 8 * (TT).dF (cm c) (cm c'))) := by
    obtain ⟨x, hx⟩ : ∃ x, x = (TT).dF (cm c) (cm c') := ⟨_, rfl⟩
    have h1 : lostShare (Cubes.box 0 fun _ ↦ T) (cm c' - cm c) ≤ 4 * ((TT).L : ℝ) ^ m * x / T := by
      refine (lostShare_box_le hT hTN _).trans (div_le_div_of_nonneg_right ?_ hT'.le)
      have h2 := (div_le_iff₀ hLm).1 ((TT).dF_ge_dinf hm (cm c) (cm c'))
      rw [← hx] at h2
      have h3 (μ : Fin 4) : (Blocks.cd ((cm c' - cm c) μ) : ℝ) ≤ x * ((TT).L : ℝ) ^ m := by
        refine le_trans ?_ h2
        rw [Blocks.dinf_comm]
        exact_mod_cast Blocks.cd_le_dinf (cm c') (cm c) μ
      refine (sum_le_sum fun μ _ => h3 μ).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have h4 : x ≤ 8 / F.δI * Real.exp (F.δI / 8 * x) := by
      have h5 := (Real.add_one_le_exp (F.δI / 8 * x))
      rw [div_mul_eq_mul_div, le_div_iff₀ hI]
      linarith only [h5]
    rw [← hx]
    have h6 : Real.exp (-(F.δI / 2 / 2 * x)) = Real.exp (-(F.δI / 8 * x)) * Real.exp (-(F.δI / 8 * x)) := by rw [← Real.exp_add]; congr 1; ring
    have h7 : Real.exp (-(F.δI / 8 * x)) * Real.exp (F.δI / 8 * x) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hE := (Real.exp_pos (-(F.δI / 8 * x))).le
    calc _ ≤ K * Real.exp (-(F.δI / 2 / 2 * x)) * (4 * ((TT).L : ℝ) ^ m * (8 / F.δI * Real.exp (F.δI / 8 * x)) / T) :=
          mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) hT'.le)) (mul_nonneg hK₀ (Real.exp_pos _).le)
      _ = K * (32 * ((TT).L : ℝ) ^ m / (F.δI * T)) * Real.exp (-(F.δI / 8 * x)) * (Real.exp (-(F.δI / 8 * x)) * Real.exp (F.δI / 8 * x)) := by rw [h6]; field_simp; ring
      _ = _ := by rw [h7, mul_one]
  have hrow (c : LBond (TT)) : ∑ c', K * Real.exp (-(F.δI / 2 / 2 * (TT).dF (cm c) (cm c'))) * lostShare (Cubes.box 0 fun _ ↦ T) (cm c' - cm c) ≤ K * (32 * ((TT).L : ℝ) ^ m / (F.δI * T)) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) := by
    refine (sum_le_sum fun c' _ => hlost c c').trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_bonds_le A.hRM (by linarith only [hI]) (A.r1_of (by linarith only [hI])) c) (mul_nonneg hK₀ (by positivity))
  have hcol (c' : LBond (TT)) : ∑ c, K * Real.exp (-(F.δI / 2 / 2 * (TT).dF (cm c) (cm c'))) * lostShare (Cubes.box 0 fun _ ↦ T) (cm c' - cm c) ≤ K * (32 * ((TT).L : ℝ) ^ m / (F.δI * T)) * (8 * (TT).toContSeq.c1 (1 / 2) (F.δI / 8)) := by
    refine (sum_le_sum fun c _ => hlost c c').trans ?_
    simp only [(TT).dF_comm _ (cm c')]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_exp_bonds_le A.hRM (by linarith only [hI]) (A.r1_of (by linarith only [hI])) c') (mul_nonneg hK₀ (by positivity))
  have hP₁ (c c' : LBond (TT)) (y : Mat) : P c c' 0 y = 0 := by
    rw [hP]
    beta_reduce
    rw [zero_mul, hn₀, Complex.zero_re, ite_self]
  have hP₂ (c c' : LBond (TT)) (y : Mat) : P c c' y 0 = 0 := by
    have h1 : ∀ ι, A.stayK Sb comp Yc (comp c) ι (Ψ ι) (Pi.single c' 0) c = 0 := fun ι => by rw [Pi.single_zero, map_zero]; rfl
    rw [hP]
    beta_reduce
    rw [tsum_congr h1, tsum_zero, mul_zero, hn₀, Complex.zero_re, ite_self]
  have hQ : (Cubes.box (0 : Site (SequenceAverages.N0 (TT))) fun _ ↦ T).Nonempty := ⟨0, Cubes.mem_box.2 fun μ => Cubes.mem_arc.2 (by rw [sub_self, ZMod.val_zero]; exact hT)⟩
  rw [hform hf, ← hK]
  exact sum_sub_le_of_translates hQ (fun c => cm c) P hP₁ hP₂ (fun c c' => mul_nonneg hK₀ (Real.exp_pos _).le) hbd g hg f
    (fun s => (hloc s).trans_eq (hform fun c hc => by rw [hf c hc]; exact ite_self _)) hrow hcol

end ActStep

end CoreLean.WalkFamilies

end
