module

public import CoreLean.DT4a

@[expose] public section

/-! # `cor:direct-terms`(i): the gauge covariance of the moved pair

Proof of `cor:direct-terms`(i), "The invariance": "For a bond `b`,
`u(b₋)e^{ia₀𝐀(b)}𝐔(b)u(b₊)^{−1} = e^{ia₀Ad_{u(b₋)}𝐀(b)}𝐔^u(b)`, so that `e^{ia₀Ad_u𝐀}𝐔^u = (e^{ia₀𝐀}𝐔)^u`
[...] by `eq:current-expansion` and the covariance of the current `eq:current-covariance`,
`𝐅(𝐔^u, Ad_u𝐀) = Ad_u𝐅(𝐔, 𝐀)`. So the moved pair of the transformed data is the transform of the moved pair by `u`."
The second entry of the moved pair being `𝐉 + J(e^{ia₀𝐀}𝐔) − J(𝐔)` (`movedSecond_zero`), and the current at an interior
bond reading the configuration on the bonds of `X` (`nbhd_mem`), where the configuration of the transformed pair is
`𝐔^u` (`pairConfig_gaugePair`): the transform by `u^{−1}` of the moved pair of the transformed data has the first entry
and the second entry at the interior bonds of the moved pair (`movedPair_gauge`), with values in `𝔤^c`
(`movedPair_gauge_mem`); `u` undoes `u^{−1}` (`gaugePair_inv`); `expMul_gauge` is the identity of the bonds.
* `expMul_gauge`, `pairConfig_gaugePair`, `pairConfig_mem`, `gaugePair_inv`, `movedPair_gauge`,
  `movedPair_gauge_mem`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

omit [NeZero N] in
/-- **`e^{ia₀Ad_u𝐀}𝐔^u = (e^{ia₀𝐀}𝐔)^u`.** -/
theorem expMul_gauge (V : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) :
    expMul (aC S) (AdF1 u A) (V.gauge u) = (expMul (aC S) A V).gauge u := by
  funext μ x
  show expU ((Complex.I * aC S) • Ad (u x) (A μ x)) * (u x * V μ x * (u (x + unit _ μ))⁻¹) =
    u x * (expU ((Complex.I * aC S) • A μ x) * V μ x) * (u (x + unit _ μ))⁻¹
  rw [← Ad_smul, ← expU_conj]
  group

omit [NeZero N] in
/-- **The configuration of the transformed pair is `𝐔^u` on the bonds of `X`.** -/
theorem pairConfig_gaugePair {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    (u : Site (SequenceAverages.N0 S) → GLN) {c : Fin 4 × Site (SequenceAverages.N0 S)}
    (hc : c ∈ supportBondSet S (fineSet S X)) :
    pairConfig S (gaugePair S u q) c.1 c.2 = (pairConfig S q).gauge u c.1 c.2 := by
  show supportedConfigValue S (fineSet S X) (gaugePair S u q).1 c.1 c.2 = _
  unfold supportedConfigValue
  rw [dif_pos hc]
  rfl

omit [NeZero N] in
theorem pairConfig_mem {X : Set (Tor (ellT S.L S.mT))} {p : PairOn (N := N) S X}
    (hp : ∀ b, p.1 b ∈ G.complexified) (ν : Fin 4) (y : Site (SequenceAverages.N0 S)) :
    pairConfig S p ν y ∈ G.complexified := by
  show supportedConfigValue S (fineSet S X) p.1 ν y ∈ G.complexified
  unfold supportedConfigValue
  split_ifs
  · exact hp _
  · exact G.complexified.one_mem

omit [NeZero N] in
/-- **`(p^{u^{−1}})^u = p`.** -/
theorem gaugePair_inv {X : Set (Tor (ellT S.L S.mT))} (p : PairOn (N := N) S X)
    (u : Site (SequenceAverages.N0 S) → GLN) : gaugePair S u (gaugePair S (fun x => (u x)⁻¹) p) = p := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show u x * supportedConfigValue S (fineSet S X) (gaugePair S (fun x => (u x)⁻¹) p).1 μ x *
      (u (x + unit _ μ))⁻¹ = p.1 ⟨(μ, x), hb⟩
    rw [configValue_on S _ hb]
    show u x * ((u x)⁻¹ * supportedConfigValue S (fineSet S X) p.1 μ x * ((u (x + unit _ μ))⁻¹)⁻¹) *
      (u (x + unit _ μ))⁻¹ = _
    rw [configValue_on S _ hb]
    group
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show Ad (u x) (formValue S X (gaugePair S (fun x => (u x)⁻¹) p).2 μ x) = p.2 ⟨(μ, x), hb⟩
    rw [formValue_on S _ hb]
    show Ad (u x) (Ad (u x)⁻¹ (formValue S X p.2 μ x)) = _
    rw [formValue_on S _ hb, ← Ad_mul, mul_inv_cancel, Ad_one]

omit [NeZero N] in
/-- **The moved pair is gauge covariant at the first entry and at the interior bonds**: the transform by `u^{−1}` of
the moved pair of `(𝐔^u, Ad_u𝐉)` with the field `Ad_u𝐀` has the first entry of the moved pair of `(𝐔, 𝐉)` with `𝐀`
and its second entry at the interior bonds. -/
theorem movedPair_gauge (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    (A : Form1 N (SequenceAverages.N0 S)) {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified) :
    (gaugePair S (fun x => (u x)⁻¹) (movedPair S hG (gaugePair S u q) (AdF1 u A) 0)).1 = (movedPair S hG q A 0).1 ∧
      ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
        (gaugePair S (fun x => (u x)⁻¹) (movedPair S hG (gaugePair S u q) (AdF1 u A) 0)).2 b =
          (movedPair S hG q A 0).2 b := by
  refine ⟨funext fun b => ?_, fun b hint => ?_⟩
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show (u x)⁻¹ * supportedConfigValue S (fineSet S X) (movedPair S hG (gaugePair S u q) (AdF1 u A) 0).1 μ x *
      ((u (x + unit _ μ))⁻¹)⁻¹ =
      expU (Complex.I • (((a0 S : ℝ) : ℂ) • A μ x)) * supportedConfigValue S (fineSet S X) q.1 μ x
    rw [configValue_on S _ hb]
    show (u x)⁻¹ * (expU (Complex.I • (((a0 S : ℝ) : ℂ) • Ad (u x) (A μ x))) *
      pairConfig S (gaugePair S u q) (μ, x).1 (μ, x).2) * ((u (x + unit _ μ))⁻¹)⁻¹ = _
    rw [pairConfig_gaugePair S q u hb]
    show (u x)⁻¹ * (expU (Complex.I • (((a0 S : ℝ) : ℂ) • Ad (u x) (A μ x))) *
      (u x * supportedConfigValue S (fineSet S X) q.1 μ x * (u (x + unit _ μ))⁻¹)) * ((u (x + unit _ μ))⁻¹)⁻¹ = _
    rw [← Ad_smul, ← Ad_smul, ← expU_conj]
    group
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show Ad (u x)⁻¹ (formValue S X (movedPair S hG (gaugePair S u q) (AdF1 u A) 0).2 μ x) =
      movedSecond S hG (pairConfig S q) (formValue S X q.2) A 0 μ x
    rw [formValue_on S _ hb]
    show Ad (u x)⁻¹ (movedSecond S hG (pairConfig S (gaugePair S u q)) (formValue S X (gaugePair S u q).2)
      (AdF1 u A) 0 μ x) = _
    have c0 : formValue S X (gaugePair S u q).2 μ x = Ad (u x) (formValue S X q.2 μ x) := by
      rw [formValue_on S _ hb]; rfl
    have hV : ∀ c ∈ nbhd S (μ, x), pairConfig S (gaugePair S u q) c.1 c.2 = (pairConfig S q).gauge u c.1 c.2 :=
      fun c hc => pairConfig_gaugePair S q u (nbhd_mem S hint hc)
    have c1 : current (aC S) hG (pairConfig S (gaugePair S u q)) μ x =
        Ad (u x) (current (aC S) hG (pairConfig S q) μ x) := by
      rw [current_local S hG _ ((pairConfig S q).gauge u) μ x hV, current_gauge (aC S) hG _ hu]
      rfl
    have c2 : current (aC S) hG (expMul (aC S) (AdF1 u A) (pairConfig S (gaugePair S u q))) μ x =
        Ad (u x) (current (aC S) hG (expMul (aC S) A (pairConfig S q)) μ x) := by
      rw [current_local S hG _ (expMul (aC S) (AdF1 u A) ((pairConfig S q).gauge u)) μ x fun c hc => ?_,
        expMul_gauge, current_gauge (aC S) hG _ hu]
      · rfl
      · show expU ((Complex.I * aC S) • AdF1 u A c.1 c.2) * pairConfig S (gaugePair S u q) c.1 c.2 =
          expU ((Complex.I * aC S) • AdF1 u A c.1 c.2) * (pairConfig S q).gauge u c.1 c.2
        rw [hV c hc]
    rw [movedSecond_zero, movedSecond_zero, c0, c1, c2, ← Ad_sub, ← Ad_add, Ad_inv_Ad]

/-- **The second entry of the transform by `u^{−1}` of the moved pair of the transformed data lies in `𝔤^c`.** -/
theorem movedPair_gauge_mem (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))} {q : PairOn (N := N) S X}
    {A : Form1 N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (hq1 : ∀ b, q.1 b ∈ G.complexified) (hq2 : ∀ b, q.2 b ∈ G.lieC) (hA : ∀ μ x, A μ x ∈ G.lieC) :
    ∀ b, (gaugePair S (fun x => (u x)⁻¹) (movedPair S hG (gaugePair S u q) (AdF1 u A) 0)).2 b ∈ G.lieC := by
  rintro ⟨⟨μ, x⟩, hb⟩
  show Ad (u x)⁻¹ (formValue S X (movedPair S hG (gaugePair S u q) (AdF1 u A) 0).2 μ x) ∈ G.lieC
  rw [formValue_on S _ hb]
  refine GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hu x)) ?_
  show movedSecond S hG (pairConfig S (gaugePair S u q)) (formValue S X (gaugePair S u q).2) (AdF1 u A) 0 μ x ∈
    G.lieC
  rw [movedSecond_zero]
  have hV : ∀ ν y, pairConfig S q ν y ∈ G.complexified := pairConfig_mem S hq1
  have hV' : ∀ ν y, pairConfig S (gaugePair S u q) ν y ∈ G.complexified := pairConfig_mem S fun c =>
    G.complexified.mul_mem (G.complexified.mul_mem (hu _) (hV _ _)) (G.complexified.inv_mem (hu _))
  have hAd : ∀ ν y, AdF1 u A ν y ∈ G.lieC := fun ν y => GaugeGroup.Ad_mem_lieC hG (hu y) (hA ν y)
  have c0 : formValue S X (gaugePair S u q).2 μ x ∈ G.lieC := by
    rw [formValue_on S _ hb]
    show Ad (u x) (formValue S X q.2 μ x) ∈ G.lieC
    rw [formValue_on S _ hb]
    exact GaugeGroup.Ad_mem_lieC hG (hu x) (hq2 _)
  exact (G.lieCSubmodule hG).add_mem c0 ((G.lieCSubmodule hG).sub_mem
    (current_mem (aC S) hG (expMul_mem (aC S) hG hV' hAd) μ x) (current_mem (aC S) hG hV' μ x))

end RetainedSmallField
end CoreLean

end
