module

public import CoreLean.GWK1
public import CoreLean.WalkClippedVectorKernel
public import CoreLean.WalkDirichletEllipticInputs
public import CoreLean.SBW42

@[expose] public section

/-! # `lem:g-walks`: `K(h_□)G_□h_□` on a single block at a configuration small on `□̃⁵`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). At a configuration `V` small on `□̃⁵` whose links
and their inverses at most double norms, the inputs of `gwK_single` hold with the clipped data of the local sequence
(`clipped_cube_data_of_agree`: a field `B` regular on the Dirichlet domain `D_□` with the constant `α = 18L²(α₀ + α₁)` and
a gauge transformation `u` with `V = (e^{iB})^u` near `D_□`): the clipped vector kernel
(`clipped_cube_vector_estimates_of_agree`, with its numbers in absolute value, `ClippedVectorKernel.abs`), the curvature
`‖plaq − 1‖ ≤ 10αL·L^{-j_□(x)}` at the bonds of `D_□` (`dirichlet_plaquette_curvature_bound_at_site`), and the box bound of
the averaging derivative with the constant `3` (`Qat_dirichlet_bound_of_agree`).
* `ClippedVectorKernel.abs`, `gwKv`, `gwKg`, `gwK_single_small`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox SmallPlaquettes WalkCommutators

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The clipped vector kernel with its numbers in absolute value.** -/
lemma _root_.CoreLean.WalkLocal.ClippedVectorKernel.abs {T : SeqDom} {U : Config N (SequenceAverages.N0 T)}
    {P : Module.End ℂ (Form1 N (SequenceAverages.N0 T))} {Bv Bg : ℝ} (h : ClippedVectorKernel T U P Bv Bg) :
    ClippedVectorKernel T U P |Bv| |Bg| := by
  have ha := SequenceAverages.a0_pos T
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  constructor
  · intro y y' z hy hy' hz J K F Γ hF hΓ hJs hKs hJb hKb
    refine (h.values hy hy' hz hF hΓ hJs hKs hJb hKb).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
      (by positivity)
  · intro y y' z hy hy' hz J F hF hJs hJb ν
    refine (h.gradient hy hy' hz hF hJs hJb ν).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
      (by positivity)

/-- The value number of the clipped vector kernel of a local sequence, in absolute value. -/
def gwKv (T : SeqDom) (N : ℕ) (KoW CW' Koₜ Cₜ α : ℝ) : ℝ :=
  |Cv T (dsf1 T N) (CsV T N (dsf0 T) α (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ (dsf1 T N)))
    (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8)|

/-- The gradient number of the clipped vector kernel of a local sequence, in absolute value. -/
def gwKg (T : SeqDom) (N : ℕ) (KoW CW' Koₜ Cₜ α : ℝ) : ℝ :=
  |Cg T (dsf1 T N) (CsV T N (dsf0 T) α (cDec T N (dsf0 T) α (etaW T N KoW CW' α) Cₜ Koₜ (dsf1 T N)))
    (864 * Real.sqrt 8 * N * (T.L : ℝ) ^ 8) α|

/-- **`K(h_□)G_□h_□` on a single block at a configuration small on `□̃⁵`**. -/
theorem gwK_single_small (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ a cQ Ko CQ KoW CW' Koₜ Cₜ : ℝ, 0 < a ∧ 0 < cQ ∧ 0 ≤ Ko ∧ 0 ≤ CQ ∧
      ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM → 12 * S.L ^ 2 ≤ S.L ^ S.mM →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
      ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q) (V : Config N (SequenceAverages.N0 S)) {α₀ α₁ : ℝ},
        0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ a →
        18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) * S.L ≤ cQ → Ko * (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) * S.L) ≤ cQ →
        Real.exp (4 * (S.L : ℝ) ^ 3 * CQ * (Ko * (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) * S.L))) - 1 ≤ 1 →
        18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ 1 / 512 → 10 * (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) * S.L ≤ 1 / 2 →
        SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α₀ α₁ →
        (∀ μ z (Z : Mat), ‖Ad (V μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
        ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
          (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
        ∀ (J : Form1 N (SequenceAverages.N0 S)) (y₀ : Bp S) {m : ℝ}, 0 ≤ m → (∀ μ x, ‖J μ x‖ ≤ m) →
          (∀ μ x, bc S.toDomSeq x ≠ y₀.1 → J μ x = 0) → ∀ μ x,
          ‖gwK hG hM hR hme heM hD V q J μ x‖ ≤
            vectorEllipticConstant S N (10 * (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) * S.L) 3
              (7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N) C1 C2
              (gwKv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ
                (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)))
              (gwKg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ
                (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁))) / (S.L : ℝ) ^ S.mM *
              Real.exp (-(7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N *
                S.dF (bc S.toDomSeq x) y₀.1)) * m := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨m₀, hm₀, a, KoW, CW', Koₜ, Cₜ, ha, hKer⟩ := clipped_cube_vector_estimates_of_agree G hGc hG hconn
    (2 * h₀ + 1) hL3
  obtain ⟨cQ, Ko, CQ, hcQ, hKo, hCQ, hQat⟩ := Qat_dirichlet_bound_of_agree h₀ hh₀ G hGc
  refine ⟨m₀, hm₀, a, cQ, Ko, CQ, KoW, CW', Koₜ, Cₜ, ha, hcQ, hKo, hCQ, ?_⟩
  intro S hSh hM3 hML hRMS hn hM hR e m' hme heM he hmm hRe hD q hq V α₀ α₁ hα₀ hα₁ h32 ha' hc1 hc2 hc3 h512 hω
    hsmall hlink C1 C2 hC10 hC1 hC20 hC2 J y₀ m hm hJ hsupp μ x
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hαnn : 0 ≤ 18 * (S.L : ℝ) ^ 2 * (α₀ + α₁) := by positivity
  -- the kernel
  have hker := (hKer S hSL hM hR hme heM he hmm hRe' hD (wideDom_univ S) V V (fun _ _ _ => rfl) α₀ α₁ hα₀ hα₁ h32
    ha' q hq hsmall).abs
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hker
  have hker' : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q)
      (gwKv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)))
      (gwKg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N KoW CW' Koₜ Cₜ
        (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁))) := by
    rw [vectorCubeGreen_cubeT hme heM hD hG V hq]
    exact hker
  -- the clipped data
  obtain ⟨hW, B, u, huG, -, hreg, hU⟩ := clipped_cube_data_of_agree hM hR hme heM hD G hG (wideDom_univ S) he hq V V
    (fun _ _ _ => rfl) hα₀ hα₁ h32 hsmall
  have hu : ∀ z, ((u z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => G.unitary _ (huG z)
  have hRMT2 := cubeT_RM hme heM hD hq he
  have hRMT18 : 18 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) := by
    rw [cubeT_RL hme heM hD hq]
    have hpow : S.L ^ (e - m') ≤ S.L ^ e := Nat.pow_le_pow_right S.Lpos (Nat.sub_le e m')
    change 18 * (S.L : ℝ) ≤ ((S.L ^ e : ℕ) : ℝ)
    exact_mod_cast (by omega : 18 * S.L ≤ S.L ^ e)
  have hnT := cubeT_nT hme heM hD hq (hm₀.trans hmm)
  -- the curvature
  have hP : ∀ μ x, x ∈ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM →
      ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
        ‖((plaq V μ' ν' y : GLN) : Mat) - 1‖ ≤
          (10 * (18 * (S.L : ℝ) ^ 2 * (α₀ + α₁)) * S.L) *
            (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^
              (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc x)⁻¹ := by
    intro μ x hx μ' ν' y _ hc
    have hx' : x ∈ scalarCubeDir (S := S) hM hR hme heM hD q := by
      rw [scalarCubeDir_univ hM hR hme heM hD hq]; exact hx
    exact dirichlet_plaquette_curvature_bound_at_site (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) G hRMT2
      hW hreg hαnn h512 V u hu hU hx' hc
  -- the averaging derivative
  have hQ := hQat (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hSh hRMT2 hnT hW hreg hαnn hc1 hc2 hc3 u hu V hU
  have hρ := (mul_pos (by norm_num : (0 : ℝ) < 7 / 8) (dsf1_pos (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)).le
  exact gwK_single hme heM hD hG V hM3 hML hRMS hn hq hRMT18 J y₀ (abs_nonneg _) (abs_nonneg _) hm hJ hsupp
    (by positivity) hω (by norm_num) hρ le_rfl hker' hC10 hC1 hC20 hC2 hlink hP hQ μ x

end WalkFamilies
end CoreLean

end
