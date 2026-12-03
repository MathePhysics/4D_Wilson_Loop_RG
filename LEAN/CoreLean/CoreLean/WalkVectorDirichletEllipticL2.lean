import CoreLean.WalkVectorDirichletCurvatureL2

/-! The full elliptic contribution to the differentiated vector remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds PartitionUnity SmallFieldBlocks SmallPlaquettes
  WalkBridge VecUnits SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

set_option maxHeartbeats 1600000 in
-- Keep the four local operators folded during the additive computation.
/-- The exact decomposition of the elliptic commutator into the
Laplacian, curvature, and averaging-constraint commutators. -/
theorem elliptic_cutoff_comm_decomp (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) (v : Forms) :
    HL h (Asop S hG U v) - Asop S hG U (HL h v) =
      laplacianCutoffComm U h v + curvatureCutoffComm hG U h v + constraintCutoffComm U h v := by
  funext i x
  let a : ℂ := SequenceAverages.a0 S
  let Q := SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1
  let w := HL h v
  let d (f : Forms) := Lap a U (f i) x
  let k (f : Forms) := Kop a U f i x
  let F (f : Forms) := hessOp' a hG U f i x
  let q (f : Forms) := Q f i x
  have hA (f : Forms) : Asop S hG U f i x = d f + k f + F f + q f :=
    Asop_eq_laplacian_add_curvature S hG U f i x
  change (h x : ℂ) • Asop S hG U v i x - Asop S hG U w i x =
    ((h x : ℂ) • d v - d w) +
      (((h x : ℂ) • k v - k w) + ((h x : ℂ) • F v - F w)) +
      ((h x : ℂ) • q v - q w)
  rw [hA v, hA w]
  simp only [smul_add]
  abel

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option maxHeartbeats 2200000 in
-- Combine the local norm bounds with their common physical prefactor.
/-- The complete elliptic term in the differentiated vector remainder,
on retained sites of an original output block. The inputs are the
order-one value and order-zero gradient profiles of the local field.
The bound includes the full inverse walk size and inverse output spacing. -/
theorem vector_dirichlet_elliptic_comm_l2
    (U : Config N (SequenceAverages.N0 S)) (hFine : 1 < SequenceAverages.N0 S) (hM3 : 3 ≤ S.mM)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (y p₀ : Bp S) (Y : Finset Fine) (hY : Y ⊆ block(y.1)) (hYD : ∀ x ∈ Y, S.ef x ∈ ΩD) (v : Forms)
    {C₁ C₂ K ω σ A B c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K)
    (hω₀ : 0 ≤ ω) (hω : ω ≤ 1 / 96) (hσ : 0 ≤ σ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hLip : ∀ x z, |prof x - prof z| ≤ C₁ * |x - z|)
    (hDiff : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hlink : ∀ i x Z, ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U i x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hlinkHS : ∀ i x Z, hs (Ad (U i x)⁻¹ Z) ≤ 2 * hs Z)
    (hP : ∀ i x, x ∈ Y → ∀ μ ν z, μ < ν → Contains μ ν z i x →
      ‖((plaq U μ ν z : Matˣ) : Mat) - 1‖ ≤ ω * ((S.L : ℝ) ^ S.toDomSeq.sc y.1)⁻¹)
    (hQ : ∀ (f : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U f q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖f b.2 b.1‖)
    (hsum : ∑ p : Bp S, Real.exp (-(σ * S.dF y.1 p.1)) ≤ c)
    (hV : ∀ p : Bp S, n2 (restr (↑(block(p.1)) : Set Fine) v) ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc p.1) * A * Real.exp (-(σ * S.dF p.1 p₀.1)))
    (hgrad : ∀ (ν : Fin 4) (p : Bp S), n2 (restr (↑(block(p.1)) : Set Fine)
        (vectorDfw (SequenceAverages.a0 S : ℂ) U ν v)) ≤ B * Real.exp (-(σ * S.dF p.1 p₀.1))) :
    let h := hWDir S hM hR hD q
    let L := (S.L : ℝ)
    let a := SequenceAverages.a0 S * L ^ S.toDomSeq.sc y.1
    let ε := Real.log L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let R := 16 * L + 4
    let k₁ := 776 * max C₁ 3 * L + 3
    let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
    let CΔ := 4 * k₁ * L * (1 + 2 * Real.exp (2 * σ * (L + 4)) * c) * B + 4 * k₂ * L ^ 2 * A
    let CF := 72 * (60 + 252 * (N : ℝ) * Real.sqrt N) * Real.sqrt N * (k₁ * L) * ω *
      (Real.exp (16 * σ) * c * (L * Real.exp (8 * ε)) * A)
    let CQ := Real.exp (2 * σ * R) * c * √((N : ℝ) ^ 3) * (768 * N * L * K ^ 2 * (k₁ * L ^ 3)) *
      √(L * Real.exp (ε * R)) * A
    n2 (restr (↑Y : Set Fine) (HL h (Asop S hG U v) - Asop S hG U (HL h v))) ≤
      (CΔ + CF + CQ) / (L ^ S.mM * a) * Real.exp (-(σ * S.dF y.1 p₀.1)) := by
  classical
  dsimp only
  let h := hWDir S hM hR hD q
  let vΔ := laplacianCutoffComm U h v
  let vF := curvatureCutoffComm hG U h v
  let vQ := constraintCutoffComm U h v
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha := SequenceAverages.a0_pos S
  have hSmallRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith only [hL, hRM]
  have hΔ := vector_dirichlet_laplacian_comm_l2 hM hR hD U hM3 q
    hC₁ hC₂ hLip hDiff y p₀ Y hY hYD v hσ hA hB hc hsum hlinkHS (hV y) hgrad
  have hF := vector_dirichlet_curvature_comm_l2 hG hM hR hD U hFine hM3 hSmallRM q
    y p₀ Y hY v hC₁ hω₀ hω hσ hA hc hLip hlink hP hsum hV
  have hQ' := (n2_restr_mono hY vQ).trans
    (vector_dirichlet_constraint_comm_l2 hM hR hD U q hq hRM hn hK hC₁ hσ hA hc hLip hQ y p₀ hsum v hV)
  have h_add (f g : Forms) :
      restr (↑Y : Set Fine) (f + g) = restr (↑Y : Set Fine) f + restr (↑Y : Set Fine) g := by
    funext i x
    simp only [restr, Pi.add_apply]
    split_ifs <;> simp
  rw [elliptic_cutoff_comm_decomp hG U, h_add, h_add]
  have hd := n2_add (restr (↑Y : Set Fine) vΔ) (restr (↑Y : Set Fine) vF)
  have hf := n2_add (restr (↑Y : Set Fine) vΔ + restr (↑Y : Set Fine) vF) (restr (↑Y : Set Fine) vQ)
  refine hf.trans ((add_le_add hd le_rfl).trans ((add_le_add (add_le_add hΔ hF) hQ').trans_eq ?_))
  ring

end WalkLocal
end CoreLean
