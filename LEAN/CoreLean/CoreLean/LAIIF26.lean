module

public import CoreLean.LP4r
public import CoreLean.LAIIF25

@[expose] public section

/-! # The deviation of the representative of `□₀` with values in `𝔤^c`

BALABAN_CORE.tex, `lem:layer-pair`(iv) on `□₀`: for a representative `(𝐔, 𝐉) = (e^{ia₀A'}U, 𝐉)` of `□₀` (`CubePairRep`),
`A'` with values in `𝔤^c`, `|U(∂p) − id| ≤ α₀(a₀/a_{n+1})²` and `a_{n+1}‖A'‖ ≤ α₁` with `L²α₀`, `Lα₁` small, the deviation
of the derived data of `□₀` at `(U, 𝐔)` has its values in `𝔤^c` (`cube_dev_facts`): `cubeRep_dev_lieC`. With it the
hypothesis `hBl₀` of `cube_inputs_transported` is discharged (`cube_inputs_transported'`).
* `restrict_pairConfig_rep`, `cubeRep_dev_lieC`, `derivedDeviation_walk`, `WGrid.cube_inputs_transported'`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex RetainedVariational WalkLocal
  RetainedUnit SequenceOperators PairConcrete LatticePaths StepCubes Blocks RetainedGauge MultiscaleAverages
  BlockPaths RetainedAxialRepresentative

variable {N : ℕ}

/-- The restriction of the configuration of a representative to the support of the derived data is the move of the
restricted real part by `A'`. -/
theorem restrict_pairConfig_rep [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} {S : SeqDom}
    (Q : PairSetting hG S) {j : ℕ} (hjk : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ}
    {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ}
    (hrep : CubePairRep Q j hjk X α₀ α₁ q U A') :
    restrictSupport (derivedReblock S hG Q.P Q.mc j hjk Q.mc_le Q.m₁_le X)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc j hjk Q.mc_le Q.m₁_le X) ⁻¹' X) (pairConfig S q) =
      supportMove (restrictSupport (derivedReblock S hG Q.P Q.mc j hjk Q.mc_le Q.m₁_le X)
        (SeqDom.ef (derivedReblock S hG Q.P Q.mc j hjk Q.mc_le Q.m₁_le X) ⁻¹' X)
          (supportedConfigValue S (fineSet S X) U)) A' := by
  funext b
  show supportedConfigValue S (fineSet S X) q.1 b.val.1 b.val.2 =
    expU ((Complex.I * aC S) • A' b) * supportedConfigValue S (fineSet S X) U b.val.1 b.val.2
  have hb : (b.val.1, b.val.2) ∈ supportBondSet S (fineSet S X) := b.property
  have e1 : supportedConfigValue S (fineSet S X) q.1 b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), hb⟩ := dif_pos hb
  have e2 : supportedConfigValue S (fineSet S X) U b.val.1 b.val.2 = U ⟨(b.val.1, b.val.2), hb⟩ := dif_pos hb
  rw [e1, e2]
  exact hrep.rep _

/-- **The deviation of the representative of `□₀` lies in `𝔤^c`** (see the module documentation). -/
theorem cubeRep_dev_lieC [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ} (q : PairOn (N := N) S (cube0 S n k))
      (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (A' : XBonds S (cube0 S n k) → Matrix (Fin N) (Fin N) ℂ),
      0 ≤ α₀ → 0 < α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      ∀ cb, derivedDeviation S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
        (restrictSupport (derivedReblock S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k))
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)) ⁻¹' (cube0 S n k))
          (supportedConfigValue S (fineSet S (cube0 S n k)) U))
        (restrictSupport (derivedReblock S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k))
          (SeqDom.ef (derivedReblock S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)) ⁻¹' (cube0 S n k))
          (pairConfig S q)) cb ∈ Gg.lieC := by
  obtain ⟨c, K, hc, -, hF⟩ := cube_dev_facts Gg hG hGc R₀ P₀ hP₀
  refine ⟨c, hc, ?_⟩
  intro S Q hL hSame hϱ hM n hn k α₀ α₁ q U A' h0 h1 hc0 hc1 hrep cb
  have hUb : LatticeKappa.IsGField Gg (supportedConfigValue S (fineSet S (cube0 S n k)) U) := by
    intro μ x
    unfold supportedConfigValue
    split_ifs with h
    · exact hrep.real_mem _
    · exact Gg.carrier.one_mem
  have hsp : 0 < sp S.L S.k (n + 1) := sp_pos (by have := S.three_le_L; omega) (n + 1)
  have hA : ∀ b, sp S.L S.k (n + 1) * ‖A' b‖ ≤ α₁ := by
    intro b
    have h1 : ‖A' b‖ ≤ sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') := by
      have hv : formValue S (cube0 S n k) A' b.val.1 b.val.2 = A' b := dif_pos b.property
      have := le_supOn (f := fun q : Fin 4 × Site (SequenceAverages.N0 S) => ‖formValue S (cube0 S n k) A' q.1 q.2‖)
        (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1) (a := b.val) b.property
      rw [hv] at this
      exact this
    exact (mul_le_mul_of_nonneg_left h1 hsp.le).trans hrep.form_sup
  have hd := (hF S Q hL hSame hϱ hM (n + 1) (by omega) hn (stepCube S n k) (isScaleCube_stepCube S n k)
    (supportedConfigValue S (fineSet S (cube0 S n k)) U) hUb α₀ α₁ h0 h1 hc0 hc1 hrep.real_plaq A' hrep.form_mem
    hA).2.2.1 cb
  rw [restrict_pairConfig_rep Q hn hrep]
  exact hd

/-- The deviation of `def:derived-minimiser` on the sequence is that on the walk sequence. -/
theorem derivedDeviation_walk [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} (S : SeqDom) (n mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (P : DerivedConstants hG S.L) {mc m : ℕ}
    (hm : m ≤ S.k) (hmc : mc ≤ S.mT) (hm₁ : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT)))
    (Ub V : Config N (SequenceAverages.N0 S))
    (hB : ∀ c, derivedDeviation S hG P mc m hm hmc hm₁ X
      (restrictSupport (derivedReblock S hG P mc m hm hmc hm₁ X)
        (SeqDom.ef (derivedReblock S hG P mc m hm hmc hm₁ X) ⁻¹' X) Ub)
      (restrictSupport (derivedReblock S hG P mc m hm hmc hm₁ X)
        (SeqDom.ef (derivedReblock S hG P mc m hm hmc hm₁ X) ⁻¹' X) V) c ∈ Gg.lieC) :
    ∀ c, derivedDeviation (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X
      (restrictSupport (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X)
        (SeqDom.ef (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) ⁻¹' X) Ub)
      (restrictSupport (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X)
        (SeqDom.ef (derivedReblock (walkSeq S n mw hmw hC) hG P mc m hm hmc hm₁ X) ⁻¹' X) V) c ∈ Gg.lieC := hB

namespace WGrid

/-- The constants `c`, `C`, `r` of `cube_inputs_transported`, which bound the constants of `def:derived-minimiser`; they
depend on `G` and `L` only. -/
def cubeC [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h₀ : ℕ) (hh : 1 ≤ h₀) : ℝ × ℝ × ℝ :=
  ((cube_inputs_transported Gg hG hGc hconn h₀ hh).choose,
    (cube_inputs_transported Gg hG hGc hconn h₀ hh).choose_spec.choose,
    (cube_inputs_transported Gg hG hGc hconn h₀ hh).choose_spec.choose_spec.choose)

/-- **`cube_inputs_transported` with the deviation of `□₀` in `𝔤^c` from the representative** (see the module
documentation). -/
theorem cube_inputs_transported' [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h₀ : ℕ) (hh : 1 ≤ h₀) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ (c C r : ℝ), 0 < c ∧ (1 ≤ C ∧ C = (cubeC Gg hG hGc hconn h₀ hh).2.1) ∧ (0 < r ∧ r = (cubeC Gg hG hGc hconn h₀ hh).2.2) ∧
    ∀ (G : WGrid), hS G.T = h₀ →
    ∀ (hmM : G.S'.mM = G.S.mM) (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT), Q.P.Good →
      C * Q.P.C_d * Q.P.aV1' ≤ Q.P.C_d' * min Q.P.aV1 r →
      (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (C * Q.P.C_d * Q.P.aV1')) ≤
        (cubeC Gg hG hGc hconn h₀ hh).1 * Q.P.C_d' →
    ∀ (hmcM : Q.mc + 1 ≤ G.S.mM) (hSz : GridSizesA G G.S.mM Q.mc (G.n + 1) Q.P.m₁)
      (hMesh : G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ ≤ G.S.L ^ Q.mc) (hϱ : Q.P.ϱ ≤ ((27 * G.S.L ^ Q.mc : ℕ) : ℝ))
      (hTor : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T.mT) (hTor' : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T'.mT)
      (k : Fin 4 → Fin (stepQ G.S G.n))
      (hd : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 12 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) →
        ofs (crd G.T 0 (kPt G.S G.n k)) w ∈ G.X)
      (hkX : crd G.T 0 (kPt G.S G.n k) ∈ G.X)
      (hNj : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T)
      (hNj' : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T') {α₀ α₁ : ℝ}
      (UY U₀ : Config N (SequenceAverages.N0 G.T)) (F : Form1 N (SequenceAverages.N0 G.T))
      (hrep : CubePairRep Q (G.n + 1) G.hjk (cube0 G.S G.n k) α₀ α₁
        (restrictPair G.T (cube0 G.S G.n k) UY (current (aC G.T) hG UY))
        (restrictSupport G.T (fineSet G.T (cube0 G.S G.n k)) U₀) (restrictForm G.T (cube0 G.S G.n k) F))
      (hL₀ : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱb : Q.P.ϱ ≤ Q.layer.ϱb)
      (hMc : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (h0 : 0 ≤ α₀) (h1 : 0 < α₁)
      (hc0 : (G.S.L : ℝ) ^ 2 * α₀ ≤ c) (hc1 : (G.S.L : ℝ) * α₁ ≤ c),
      CubePairRep (Q.transport G.S' G.hL hmM hmcS) (G.n + 1) (by rw [G.hk]; exact G.hjk)
          (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) α₀ α₁
          (restrictPair G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) (G.cfgT UY)
            (current (aC G.T') hG (G.cfgT UY)))
          (restrictSupport G.T' (fineSet G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) (G.cfgT U₀))
          (restrictForm G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) (G.τ.transportF1 G.X F)) ∧
      ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' cube0 G.S G.n k) μ →
        derivedMinimiser G.S' hG (Q.P.recast G.hL) Q.mc (G.n + 1) (show G.n + 1 ≤ G.S'.k by rw [G.hk]; exact G.hjk) hmcS Q.m₁_le
            (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))
            (supportedConfigValue G.T' (fineSet G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)))
              (restrictSupport G.T' (fineSet G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX))) (G.cfgT U₀)))
            (pairConfig G.T' (restrictPair G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' k hkX)) (G.cfgT UY)
              (current (aC G.T') hG (G.cfgT UY)))) (G.τ.σ μ) (G.τ.map x) =
          derivedMinimiser G.S hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n k)
            (supportedConfigValue G.T (fineSet G.T (cube0 G.S G.n k))
              (restrictSupport G.T (fineSet G.T (cube0 G.S G.n k)) U₀))
            (pairConfig G.T (restrictPair G.T (cube0 G.S G.n k) UY (current (aC G.T) hG UY))) μ x := by
  have hCI : 0 < (cubeC Gg hG hGc hconn h₀ hh).1 ∧ _ :=
    (cube_inputs_transported Gg hG hGc hconn h₀ hh).choose_spec.choose_spec.choose_spec
  obtain ⟨c₂, hc₂, hDV⟩ := cubeRep_dev_lieC Gg hG hGc R₀ P₀ hP₀
  refine ⟨c₂, (cubeC Gg hG hGc hconn h₀ hh).2.1, (cubeC Gg hG hGc hconn h₀ hh).2.2, hc₂, ⟨hCI.2.1, rfl⟩, ⟨hCI.2.2.1, rfl⟩, ?_⟩
  intro G hGh hmM hvd hdN hdN' h10 h10' Q hmcS hP hPC1 hPC2 hmcM hSz hMesh hϱ hTor hTor' k hd hkX hNj hNj' α₀ α₁
    UY U₀ F hrep hL₀ hSame hϱb hMc h0 h1 hc0 hc1
  have hB := hDV G.S Q hL₀ hSame hϱb hMc G.n G.hjk k _ _ _ h0 h1 hc0 hc1 hrep
  exact hCI.2.2.2 G hGh hmM hvd hdN hdN' h10 h10' Q hmcS hP hPC1 hPC2 hmcM hSz hMesh hϱ hTor hTor' k hd hkX hNj hNj'
    UY U₀ F hrep (derivedDeviation_walk G.S G.n G.mw G.hmw G.hC Q.P G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n k)
      (supportedConfigValue G.T (fineSet G.T (cube0 G.S G.n k)) (restrictSupport G.T (fineSet G.T (cube0 G.S G.n k)) U₀))
      (pairConfig G.T (restrictPair G.T (cube0 G.S G.n k) UY (current (aC G.T) hG UY))) hB)

end WGrid

end GridMaps
end CoreLean
