import CoreLean.PropagatorsCorTheorem

/-! Weakening a propagator estimate to common physical constants. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SequenceOperators SmallFieldBlocks SmallFieldDecay
  Transports VecUnits PairConcrete CompressedInverse SequenceAverages
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "a₀" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" r "," y "," p "]" => Real.exp (-(r * dB S y p))

/-- A larger nonnegative coefficient and a smaller decay rate give a weaker bound. -/
theorem propagatorWeight_le (y p : Bp S) {r r' b B : ℝ}
    (hr : r ≤ r') (hb : b ≤ B) (hB : 0 ≤ B) :
    b * weight[r',y,p] ≤ B * weight[r,y,p] :=
  mul_le_mul hb (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hr (dB_nonneg S y p)))) (Real.exp_pos _).le hB

omit [NeZero N] in
/-- Increase the coefficient of both the local and global cutoff norms. -/
theorem propagatorCutoff_mono {U V : Config N (SequenceAverages.N0 S)} {y : Bp S}
    {β A B : ℝ} {f : Form} (h : ScalarCutoffHolderBound U V y β f A) (hle : A ≤ B) :
    ScalarCutoffHolderBound U V y β f B :=
  ⟨h.1.trans hle, h.2.trans (mul_le_mul_of_nonneg_left hle
    (Real.rpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) _))⟩

/-- Weaken the physical scalar bounds at fixed Hölder exponents. -/
theorem ScalarPhysicalPropagatorClaims.weaken {G : GaugeGroup N} {hG : G.LieInput}
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r r' β₀ ε c cβ c'₀ c'β B Bβ B'₀ B'β : ℝ}
    (h : ScalarPhysicalPropagatorClaims hG ΩD U V r' β₀ ε c cβ c'₀ c'β)
    (hr : r ≤ r') (h₀ : c ≤ B) (hβ : cβ ≤ Bβ) (hm₀ : c'₀ ≤ B'₀) (hmβ : c'β ≤ B'β)
    (hn₀ : 0 ≤ B) (hnβ : 0 ≤ Bβ) (hnm₀ : 0 ≤ B'₀) (hnmβ : 0 ≤ B'β) :
    ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B Bβ B'₀ B'β := by
  have hs (y : Bp S) : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hScale (y p : Bp S) {C C' t : ℝ} (hc : C ≤ C') (hn : 0 ≤ C') (ht : 0 ≤ t) :
      (C * weight[r',y,p]) * t ≤ (C' * weight[r,y,p]) * t :=
    mul_le_mul_of_nonneg_right (propagatorWeight_le y p hr hc hn) ht
  constructor
  · intro y p x hx f A hA hLie hSupp hBound F E
    obtain ⟨hv, hg, hl⟩ := h.pointwise y p x hx f A hA hLie hSupp hBound
    exact ⟨hv.trans (hScale y p h₀ hn₀ (mul_nonneg (sq_nonneg _) hA)),
      fun b κ => (hg b κ).trans (hScale y p h₀ hn₀ (mul_nonneg (hs y) hA)),
      hl.trans (hScale y p h₀ hn₀ hA)⟩
  · intro y p x hx b d κ f A hA hLie hBound F g
    obtain ⟨hv, hg⟩ := h.sourcePointwise y p x hx b d κ f A hA hLie hBound
    exact ⟨fun hSupp => (hv hSupp).trans (hScale y p h₀ hn₀ (mul_nonneg (hs y) hA)),
      fun hSupp H hH hMod => (hg hSupp H hH hMod).trans (hScale y p hm₀ hnm₀ (add_nonneg hH hA))⟩
  · intro y p β hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hζ b κ f A hA hLie hSupp hBound
    exact propagatorCutoff_mono
      (h.outputHolder y p β hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hζ b κ f A hA hLie hSupp hBound)
      (hScale y p hβ hnβ (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hA)))
  · intro y p β hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hζ b d κ f A hA hLie hSupp hBound g cut
    obtain ⟨hv, hg⟩ := h.sourceHolder y p β hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hζ b d κ f A hA hLie hSupp hBound
    exact ⟨propagatorCutoff_mono hv
      (hScale y p hβ hnβ (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hA))),
      fun hβε H hH hMod => propagatorCutoff_mono (hg hβε H hH hMod)
        (hScale y p hmβ hnmβ (mul_nonneg (add_nonneg hZ₀ hZβ) (add_nonneg hH hA)))⟩
  · intro y p s t ζ F D div cut out W admissible
    obtain ⟨hv, hd, hdd⟩ := h.blockL2 y p s t ζ
    have hNorm (f : Form) : 0 ≤ physicalScalarBlockL2 p f := by
      unfold physicalScalarBlockL2
      exact mul_nonneg (sq_nonneg _) (nrm2_nonneg _ _ _)
    refine ⟨?_, ?_, ?_⟩
    · intro f hf E
      obtain ⟨h1,h2,h3⟩ := hv f hf
      have hE : 0 ≤ E := mul_nonneg (norm_nonneg _) (hNorm f)
      exact ⟨h1.trans (hScale y p h₀ hn₀ (mul_nonneg (sq_nonneg _) hE)),
        h2.trans (hScale y p h₀ hn₀ (mul_nonneg (hs y) hE)), h3.trans (hScale y p h₀ hn₀ hE)⟩
    · intro f hf E
      obtain ⟨h1,h2⟩ := hd f hf
      have hE : 0 ≤ E := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      exact ⟨h1.trans (hScale y p h₀ hn₀ (mul_nonneg (hs y) hE)), h2.trans (hScale y p h₀ hn₀ hE)⟩
    · intro f hf
      exact (hdd f hf).trans (hScale y p h₀ hn₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))

/-- Weaken the physical vector bounds at fixed Hölder exponents. -/
theorem VectorPhysicalPropagatorClaims.weaken {G : GaugeGroup N} {hG : G.LieInput}
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r r' β₀ ε c cβ c'₀ c'β B Bβ B'₀ B'β : ℝ}
    (h : VectorPhysicalPropagatorClaims hG ΩD U V r' β₀ ε c cβ c'₀ c'β)
    (hr : r ≤ r') (h₀ : c ≤ B) (hβ : cβ ≤ Bβ) (hm₀ : c'₀ ≤ B'₀) (hmβ : c'β ≤ B'β)
    (hn₀ : 0 ≤ B) (hnβ : 0 ≤ Bβ) (hnm₀ : 0 ≤ B'₀) (hnmβ : 0 ≤ B'β) :
    VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B Bβ B'₀ B'β := by
  have hs (y : Bp S) : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hScale (y p : Bp S) {C C' t : ℝ} (hc : C ≤ C') (hn : 0 ≤ C') (ht : 0 ≤ t) :
      (C * weight[r',y,p]) * t ≤ (C' * weight[r,y,p]) * t :=
    mul_le_mul_of_nonneg_right (propagatorWeight_le y p hr hc hn) ht
  constructor
  · intro y p x hx b i κ J A hA hBound hSupp F E
    obtain ⟨hv, hg, hl⟩ := h.pointwise y p x hx b i κ J A hA hBound hSupp
    exact ⟨hv.trans (hScale y p h₀ hn₀ (mul_nonneg (sq_nonneg _) hA)),
      hg.trans (hScale y p h₀ hn₀ (mul_nonneg (hs y) hA)), hl.trans (hScale y p h₀ hn₀ hA)⟩
  · intro y p x hx b d i κ J A hA hBound g
    obtain ⟨hv, hg⟩ := h.sourcePointwise y p x hx b d i κ J A hA hBound
    exact ⟨fun hSupp => (hv hSupp).trans (hScale y p h₀ hn₀ (mul_nonneg (hs y) hA)),
      fun hSupp H hH hMod => (hg hSupp H hH hMod).trans (hScale y p hm₀ hnm₀ (add_nonneg hH hA))⟩
  · intro y p β hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hζ b i κ J A hA hSupp hBound
    exact propagatorCutoff_mono
      (h.outputHolder y p β hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hζ b i κ J A hA hSupp hBound)
      (hScale y p hβ hnβ (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hA)))
  · intro y p β hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hζ b d i κ J A hA hSupp hBound g cut
    obtain ⟨hv, hg⟩ := h.sourceHolder y p β hβ₀ hβ₁ ζ Z₀ Zβ hZ₀ hZβ hζ b d i κ J A hA hSupp hBound
    exact ⟨propagatorCutoff_mono hv
      (hScale y p hβ hnβ (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hA))),
      fun hβε H hH hMod => propagatorCutoff_mono (hg hβε H hH hMod)
        (hScale y p hmβ hnmβ (mul_nonneg (add_nonneg hZ₀ hZβ) (add_nonneg hH hA)))⟩
  · intro y p s t ζ hζ F D div cut out W supported
    obtain ⟨hv, hd, hdd⟩ := h.blockL2 y p s t ζ hζ
    have hNorm (J : Form1 N (SequenceAverages.N0 S)) : 0 ≤ physicalVectorL2 J :=
      mul_nonneg (sq_nonneg _) (n2_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · intro J hJ E
      obtain ⟨h1,h2,h3⟩ := hv J hJ
      have hE : 0 ≤ E := mul_nonneg (norm_nonneg _) (hNorm J)
      exact ⟨h1.trans (hScale y p h₀ hn₀ (mul_nonneg (sq_nonneg _) hE)),
        h2.trans (hScale y p h₀ hn₀ (mul_nonneg (hs y) hE)), h3.trans (hScale y p h₀ hn₀ hE)⟩
    · intro J hJ E
      obtain ⟨h1,h2⟩ := hd J hJ
      have hE : 0 ≤ E := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      exact ⟨h1.trans (hScale y p h₀ hn₀ (mul_nonneg (hs y) hE)), h2.trans (hScale y p h₀ hn₀ hE)⟩
    · intro J hJ
      exact (hdd J hJ).trans (hScale y p h₀ hn₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))

/-- Weaken the coefficients and decay of the projection kernels. -/
theorem RetainedProjectionKernelClaims.weaken {G : GaugeGroup N} {hG : G.LieInput}
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {r r' C B : ℝ}
    (h : RetainedProjectionKernelClaims hG V ΩD r' C)
    (hr : r ≤ r') (hc : C ≤ B) (hB : 0 ≤ B) :
    RetainedProjectionKernelClaims hG V ΩD r B := by
  unfold RetainedProjectionKernelClaims
  intro D P
  have hs (y : Bp S) (k : ℤ) : 0 ≤ spacing[y] ^ k :=
    zpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) _
  constructor
  · intro y p Z
    refine (h.1 y p Z).trans ?_
    have hh := mul_le_mul_of_nonneg_right (propagatorWeight_le y p hr hc hB)
      (show 0 ≤ spacing[y] ^ (-4 : ℤ) * spacing[p] ^ (-4 : ℤ) * ‖Z‖ by
        exact mul_nonneg (mul_nonneg (hs y _) (hs p _)) (norm_nonneg _))
    convert hh using 1 <;> ring
  · intro y p Z hZ J hJ x hx x' hx' f g c C'
    obtain ⟨hv,h₁,h₂,h₃⟩ := h.2 y p Z hZ J hJ x hx x' hx'
    have hE : C * spacing[p] ^ (-4 : ℤ) * weight[r'/2,y,p] ≤ C' := by
      have hh := mul_le_mul_of_nonneg_right
        (propagatorWeight_le y p (div_le_div_of_nonneg_right hr (by norm_num : (0 : ℝ) ≤ 2)) hc hB) (hs p (-4))
      convert hh using 1 <;> ring
    have hfirst := mul_le_mul_of_nonneg_right hE (hs y (-1))
    exact ⟨hv.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _)),
      h₁.trans (mul_le_mul_of_nonneg_right hfirst (norm_nonneg _)),
      h₂.trans (mul_le_mul_of_nonneg_right hfirst (norm_nonneg _)),
      h₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (hs y (-2))) (norm_nonneg _))⟩

/-- The operator assertions are preserved when their physical estimates
are weakened to common parameters. -/
theorem RetainedPropagatorConclusion.weaken {G : GaugeGroup N} {hG : G.LieInput}
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {A : Form1 N (SequenceAverages.N0 S)}
    {r r' β₀ ε c cβ c'₀ c'β B Bβ B'₀ B'β : ℝ}
    (h : RetainedPropagatorConclusion hG ΩD U A r' β₀ ε c cβ c'₀ c'β)
    (hr : r ≤ r') (h₀ : c ≤ B) (hβ : cβ ≤ Bβ) (hm₀ : c'₀ ≤ B'₀) (hmβ : c'β ≤ B'β)
    (hn₀ : 0 ≤ B) (hnβ : 0 ≤ Bβ) (hnm₀ : 0 ≤ B'₀) (hnmβ : 0 ≤ B'β) :
    RetainedPropagatorConclusion hG ΩD U A r β₀ ε B Bβ B'₀ B'β :=
  ⟨h.invertible, h.positive, h.analytic, h.covariant,
    h.bounds.scalar.weaken hr h₀ hβ hm₀ hmβ hn₀ hnβ hnm₀ hnmβ,
    h.bounds.projection.weaken hr h₀ hn₀,
    h.bounds.vector.weaken hr h₀ hβ hm₀ hmβ hn₀ hnβ hnm₀ hnmβ⟩

end CoreLean.WalkLocal
