module

public import CoreLean.GWB3c
public import CoreLean.WalkVectorDirichletElliptic
public import CoreLean.WalkVectorDirichletContraction
public import CoreLean.GWW2

@[expose] public section

/-! # `lem:g-walks`: `K(h_□)G_□h_□` on a single block

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): `K(h_□)G_□h_□` has the block bound
`(2C_{cm}C_hL²E_KB_{sf}M_w^{-1}, 0, δ)` in `□`, by the proof of the statements of `thm:walks` on `G`. Here the bound on an
input supported in one block `Δ(y₀)`, at a configuration `V` whose links and their inverses at most double norms, at which
the clipped vector kernel of the local sequence holds, whose plaquettes containing a bond at a site of the Dirichlet domain
`D_□` are small at the scale of the local sequence, and at which the averaging derivative of the local sequence has its box
bound: near the centre (`dist ≤ M a_j`) the elliptic commutator bound of `thm:walks` (`vector_dirichlet_elliptic_bound`;
the site lies in `D_□`, `mem_cubeD_of_near`), and away from it `K(h_□)v = 0` (`K_far_of_support`).
* `gwK_apply`, `gwK_single`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse SmallFieldDecay SFBox SmallPlaquettes WalkCommutators

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- `K(h_□)G_□h_□J = h_□A_s v − A_s(h_□v)`, `v = G_□h_□J`. -/
lemma gwK_apply {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (J : Form1 N (SequenceAverages.N0 S)) :
    gwK hG hM hR hme heM hD V q J =
      HL (hWDir S hM hR hD q) (Asop S hG V (vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J))) -
        Asop S hG V (HL (hWDir S hM hR hD q)
          (vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J))) := rfl

/-- The indicator of the sites of `Ω_D`. -/
def indD (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) : Site (SequenceAverages.N0 S) → ℝ :=
  (S.ef ⁻¹' ΩD).indicator 1

lemma indD_of_mem {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ ΩD) : indD S ΩD x = 1 :=
  Set.indicator_of_mem (show x ∈ S.ef ⁻¹' ΩD from hx) 1

lemma indD_of_notMem {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∉ ΩD) : indD S ΩD x = 0 :=
  Set.indicator_of_notMem (show x ∉ S.ef ⁻¹' ΩD from hx) 1

/-- **`1_{Ω_D}K(h_□)G_□h_□`**: the commutator term cut to the sites of `Ω_D`. In the series of `G` the remainder `R_G`
stands behind the projection `π` onto the bonds of `Ω_D`, and `π1_{Ω_D} = π`; at a site outside `Ω_D` next to its
boundary the commutator itself need not vanish. -/
def gwKc {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) :
    Module.End ℂ (Form1 N (SequenceAverages.N0 S)) :=
  HL (indD S ΩD) * gwK hG hM hR hme heM hD V q

lemma gwKc_of_mem {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (J : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ ΩD) :
    gwKc hme heM hD hG V q J μ x = gwK hG hM hR hme heM hD V q J μ x := by
  show ((indD S ΩD x : ℝ) : ℂ) • gwK hG hM hR hme heM hD V q J μ x = _
  rw [indD_of_mem hx, Complex.ofReal_one, one_smul]

lemma gwKc_of_notMem {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (J : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∉ ΩD) :
    gwKc hme heM hD hG V q J μ x = 0 := by
  show ((indD S ΩD x : ℝ) : ℂ) • gwK hG hM hR hme heM hD V q J μ x = 0
  rw [indD_of_notMem hx, Complex.ofReal_zero, zero_smul]

/-- **`1_{Ω_D}K(h_□)G_□h_□` on a single block**: `‖1_{Ω_D}K(h_□)G_□h_□J(x, μ)‖ ≤ (b_E/M_w)e^{-ρd(y(x), y₀)}m` for `J` supported in
`Δ(y₀)` with `‖J‖_∞ ≤ m`, `b_E = vectorEllipticConstant`. -/
theorem gwK_single {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRMT : 18 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (J : Form1 N (SequenceAverages.N0 S)) (y₀ : Bp S) {Bv Bg ω K ρ C1 C2 m : ℝ} (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hm : 0 ≤ m) (hJ : ∀ μ x, ‖J μ x‖ ≤ m) (hsupp : ∀ μ x, bc S.toDomSeq x ≠ y₀.1 → J μ x = 0)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hρv : ρ ≤ 7 / 8 * dsf1 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
    (hKernel : ClippedVectorKernel (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V
      (vectorCubeGreen hM hR hme heM hD hG V q) Bv Bg)
    (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (hlink : ∀ μ z (Z : Mat), ‖Ad (V μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ μ x, x ∈ scalarCubeDir (S := S) hM hR hme heM hD q →
      ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
        ‖((plaq V μ' ν' y : GLN) : Mat) - 1‖ ≤
          ω * (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq.sc x)⁻¹)
    (hQ : ∀ (F : Form1 N (SequenceAverages.N0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)))
      (w : ℕ × Site (SequenceAverages.N0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) × Fin 4),
      w ∈ QB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) →
      ‖Qat (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V F w‖ ≤
        K * ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ w.1) ^ 4)⁻¹ *
          ∑ b ∈ Bq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) w.1 w.2.1 w.2.2, ‖F b.2 b.1‖)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ‖gwKc hme heM hD hG V q J μ x‖ ≤
      vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg / (S.L : ℝ) ^ S.mM *
        Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y₀.1)) * m := by
  have hbE : 0 ≤ vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg := by
    have hk : 0 ≤ max C1 (3 : ℝ) := le_max_of_le_right (by norm_num)
    unfold vectorEllipticConstant
    positivity
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  have hR0 : 0 ≤ vectorEllipticConstant S N ω K ρ C1 C2 Bv Bg / (S.L : ℝ) ^ S.mM *
      Real.exp (-(ρ * S.dF (bc S.toDomSeq x) y₀.1)) * m := by positivity
  by_cases hxΩ : S.ef x ∈ ΩD
  swap
  · rw [gwKc_of_notMem hme heM hD hG V q J μ hxΩ, norm_zero]
    exact hR0
  rw [gwKc_of_mem hme heM hD hG V q J μ hxΩ, gwK_apply]
  by_cases hxn : dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1
  · have hs := sM_pos (S := S) q.1
    have hC : scalarCubeDir (S := S) hM hR hme heM hD q =
        S.ef ⁻¹' ΩD ∩ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM := dite_eq_left hq
    have hxD : x ∈ scalarCubeDir (S := S) hM hR hme heM hD q := by
      rw [hC]
      exact ⟨hxΩ, mem_cubeD_of_near hM hR hme heM hD hq (by linarith)⟩
    have hFine : 1 < SequenceAverages.N0 S := by
      rw [SequenceAverages.N0_eq]
      have hpow := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
      omega
    have hE := vector_dirichlet_elliptic_bound hG hM hR hme heM hD V (by omega : 2 ≤ S.mM) hM3 hML hRMS hn q hq
      hRMT hFine J μ x y₀ hxΩ hBv hBg hm hJ hsupp hω₀ hω hK hρ hρv hKernel hC10 hC1 hC20 hC2 hlink
      (hP μ x hxD) hQ
    refine hE.trans (le_of_eq ?_)
    unfold vectorEllipticConstant
    ring
  · push_neg at hxn
    have h0 := K_far_of_support hM hR (inD_of_inDdir S hM hR hD hq) hG hML hRMS hn V (hWDir S hM hR hD q)
      (fun _ hz => dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hz))
      (vectorCubeGreen hM hR hme heM hD hG V q (HL (hWDir S hM hR hD q) J)) μ hxn
    rw [h0, norm_zero]
    exact hR0

end WalkFamilies
end CoreLean

end
