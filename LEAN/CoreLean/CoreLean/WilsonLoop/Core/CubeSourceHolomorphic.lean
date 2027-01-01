module

public import CoreLean.WilsonLoop.Core.CubeFieldComponents
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily
public import CoreLean.WilsonLoop.Core.ParameterSourceUniform

/-!
# The field with a source on the cubes, along a holomorphic family

Core, `def:chain-fields`, `prop:parameter-field`(iii), (iv), (vii): the function with a source on the cubes of `π_n`, whose parameters, frames, data, and sources depend on a point `e` of a complex normed space. The cubes of the field are those on which the parameters do not vanish, and they change with `e`.

* `ParameterFamilies.force_eq_of_subset`, `ParameterFamilies.sourceSolution_eq_of_subset`: the source term and the function do not depend on the cubes on which the parameters vanish.
* `ParameterFamilies.analyticAt_framedSourceSolution`: the function in a frame, for a fixed set of cubes.
* `DomainSeq.eventually_isSmallCubeSource`: **small data and sources stay small near a point**, for all parameters at once.
* `DomainSeq.analyticAt_paramCubeSourceField`: **the field with a source is holomorphic along the family**.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]

namespace ParameterFamilies

variable {T : SeqDom} {hG : G.LieInput} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))} {σ σ' : Finset (Tor (ellT T.L T.mT))}

/-- **The source term does not depend on the cubes on which the parameters vanish** (Core `prop:parameter-field`(iv), the last sentence), and small data and sources are small on the smaller set of cubes. -/
theorem force_eq_of_subset {t : Tor (ellT T.L T.mT) → ℂ} {Ψ : Quad T N} {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔡 : LBond T → Matrix (Fin N) (Fin N) ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : E.IsDefinedAt Yc σ t Ψ) (hσ : σ' ⊆ σ) (ht : ∀ c ∈ σ, c ∉ σ' → t c = 0) :
    (E.force Yc σ t Ψ 𝔧).val = (E.force Yc σ' t Ψ 𝔧).val ∧ (E.IsSmallSource Yc σ t Ψ a 𝔧 𝔡 → E.IsSmallSource Yc σ' t Ψ a 𝔧 𝔡) := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K : Finset σ, finT K = σ' := by
    refine ⟨Finset.univ.filter fun c ↦ c.1 ∈ σ', Finset.ext fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
    · exact (Finset.mem_filter.1 ((mem_finT (Finset.univ.filter fun c : σ ↦ c.1 ∈ σ') ⟨c, finT_sub _ hc⟩).1 hc)).2
    · exact (mem_finT (Finset.univ.filter fun c : σ ↦ c.1 ∈ σ') ⟨c, hσ hc⟩).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have hadm : WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) (N := N) G E.ccube E.cE E.RX E.γ E.β) (YSigma (S := T) m n Yc σ) (Quad.move (S := T) Ψ.U (0, Ψ.K, Ψ.ψ, Ψ.p)) := by
    rw [Quad.move_zero_eq]
    exact h.adm
  have h₁ : formP Set.univ (E.force Yc σ t Ψ 𝔧).val = (E.force Yc (finT K) t Ψ 𝔧).val := by
    have h₂ := (E.splitSrc Yc σ h.cells Ψ.U _ h.lie h.skew hadm K (fun c ↦ t c) (fun c ↦ h.norm_lt c c.prop) Set.univ (Or.inr ⟨rfl, fun c hc ↦ ht c c.prop fun hc' ↦ hc ((mem_finT K c).1 hc')⟩) 0 𝔧).1
    rw [Quad.move_zero_eq] at h₂
    exact h₂
  have h₂ : formP Set.univ (E.force Yc σ t Ψ 𝔧).val = (E.force Yc σ t Ψ 𝔧).val := funext fun μ ↦ funext fun x ↦ ite_eq_left (Set.mem_univ _)
  rw [h₂] at h₁
  refine ⟨h₁, fun h𝔡 ↦ ?_⟩
  have hZ : ZSigma E.hD m n Yc (finT K) ⊆ ZSigma E.hD m n Yc σ := ZSigma_mono (hD := E.hD) (m := m) (n := n) (Yc := Yc) (Finset.coe_subset.2 (finT_sub K))
  refine ⟨fun c hc ↦ h𝔡.mem c (hZ hc), le_trans (mul_le_mul_of_nonneg_left (add_le_add (layerNorm_rowRes_le hZ (rowsOf _ 𝔡)) (le_of_eq ?_)) (mul_nonneg ha (Real.exp_pos _).le)) h𝔡.le⟩
  rw [h₁]

/-- **The function with a source does not depend on the cubes on which the parameters vanish** (Core `prop:parameter-field`(iv), the last sentence, (vii)). -/
theorem sourceSolution_eq_of_subset {t : Tor (ellT T.L T.mT) → ℂ} {Ψ : Quad T N} {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔡 : LBond T → Matrix (Fin N) (Fin N) ℂ}
    (h : E.IsDefinedAt Yc σ t Ψ) (hσ : σ' ⊆ σ) (ht : ∀ c ∈ σ, c ∉ σ' → t c = 0) (h𝔡 : E.IsSmallSource Yc σ t Ψ 1 𝔧 𝔡) :
    (E.sourceSolution Yc σ t Ψ 𝔧 𝔡).val = (E.sourceSolution Yc σ' t Ψ 𝔧 𝔡).val := by
  classical
  have h𝔡' : E.IsSmallSource Yc σ' t Ψ 1 𝔧 𝔡 := (force_eq_of_subset (E := E) (𝔧 := 𝔧) (𝔡 := 𝔡) zero_le_one h hσ ht).2 h𝔡
  obtain ⟨K, rfl⟩ : ∃ K : Finset σ, finT K = σ' := by
    refine ⟨Finset.univ.filter fun c ↦ c.1 ∈ σ', Finset.ext fun c ↦ ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩⟩
    · exact (Finset.mem_filter.1 ((mem_finT (Finset.univ.filter fun c : σ ↦ c.1 ∈ σ') ⟨c, finT_sub _ hc⟩).1 hc)).2
    · exact (mem_finT (Finset.univ.filter fun c : σ ↦ c.1 ∈ σ') ⟨c, hσ hc⟩).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
  have hadm : WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) (N := N) G E.ccube E.cE E.RX E.γ E.β) (YSigma (S := T) m n Yc σ) (Quad.move (S := T) Ψ.U (0, Ψ.K, Ψ.ψ, Ψ.p)) := by
    rw [Quad.move_zero_eq]
    exact h.adm
  have hle : Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔡) + landauFieldNorm Ψ.U (fun _ ↦ 1) (E.force Yc σ t Ψ 𝔧).val) ≤ E.c₁₂ := by
    have h₁ : 1 * Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔡) + landauFieldNorm Ψ.U (fun _ ↦ 1) (E.force Yc σ t Ψ 𝔧).val) ≤ E.c₁₂ := h𝔡.le
    rwa [one_mul] at h₁
  have hle' : Real.exp (112 * κ) * landauFieldNorm Ψ.U (fun _ ↦ 1) (E.force Yc (finT K) t Ψ 𝔧).val ≤ E.c₁₂ := by
    refine le_trans ?_ h𝔡'.le
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _)) (Real.exp_pos _).le
  have h₁ : formP Set.univ (E.sourceSolution Yc σ t Ψ 𝔧 𝔡).val = (E.sourceSolution Yc (finT K) t Ψ 𝔧 𝔡).val := by
    have h₂ := (E.splitSrc Yc σ h.cells Ψ.U _ h.lie h.skew hadm K (fun c ↦ t c) (fun c ↦ h.norm_lt c c.prop) Set.univ (Or.inr ⟨rfl, fun c hc ↦ ht c c.prop fun hc' ↦ hc ((mem_finT K c).1 hc')⟩) 𝔡 𝔧).2
    rw [Quad.move_zero_eq] at h₂
    exact h₂ h𝔡.mem hle hle'
  have h₂ : formP Set.univ (E.sourceSolution Yc σ t Ψ 𝔧 𝔡).val = (E.sourceSolution Yc σ t Ψ 𝔧 𝔡).val := funext fun μ ↦ funext fun x ↦ ite_eq_left (Set.mem_univ _)
  exact h₂.symm.trans h₁

/-- **The function with a source in a frame along a holomorphic family** (Core `def:chain-fields`, `prop:parameter-field`(iii), (vii)): the statement of `analyticAt_sourceSolution` for the function formed in the frame of a gauge transformation which is holomorphic on `Y(σ)`. -/
theorem analyticAt_framedSourceSolution [CompactSpace G.carrier] {s : 𝓔 → Tor (ellT T.L T.mT) → ℂ} {Φ : 𝓔 → Quad T N} {k : 𝓔 → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔧 : 𝓔 → Form1 N (SequenceAverages.N0 T)} {𝔟 : 𝓔 → LBond T → Matrix (Fin N) (Fin N) ℂ} {e₀ : 𝓔} (hc₁₂ : 0 < E.c₁₂)
    (h : ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt Yc σ (s e) (Φ e))
    (h𝔟 : E.IsSmallSource Yc σ (s e₀) (Φ e₀) 2 (AdF1 (k e₀)⁻¹ (𝔧 e₀)) (gaugeRow (k e₀)⁻¹ (𝔟 e₀)))
    (hmem : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → gaugeRow (k e)⁻¹ (𝔟 e) c ∈ G.lieC)
    (hU : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → (Φ e).U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, AnalyticAt ℂ (fun e ↦ s e c) e₀)
    (hUa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ ((Φ e).U μ x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hKa : ∀ μ ν x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → x + unit _ ν ∈ YSigma (S := T) m n Yc σ →
      x + unit _ μ + unit _ ν ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).K μ ν x) e₀)
    (hψa : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (Φ e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ → AnalyticAt ℂ (fun e ↦ (Φ e).p μ x) e₀)
    (hka : ∀ x ∈ YSigma (S := T) m n Yc σ, AnalyticAt ℂ (fun e ↦ (k e x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (h𝔧a : ∀ μ x, T.ef x ∈ region T m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔧 e μ x) e₀)
    (h𝔟a : ∀ c : LBond T, c.1.2.1 ∈ region T m n Yc σ → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    (∀ᶠ e in 𝓝 e₀, E.IsSmallSource Yc σ (s e) (Φ e) 1 (AdF1 (k e)⁻¹ (𝔧 e)) (gaugeRow (k e)⁻¹ (𝔟 e))) ∧ AnalyticAt ℂ (fun e ↦ E.framedSourceSolution Yc σ (s e) (Φ e) (k e) (𝔧 e) (𝔟 e)) e₀ := by
  obtain ⟨hsm, H⟩ : (∀ᶠ e in 𝓝 e₀, E.IsSmallSource Yc σ (s e) (Φ e) 1 (AdF1 (k e)⁻¹ (𝔧 e)) (gaugeRow (k e)⁻¹ (𝔟 e))) ∧ AnalyticAt ℂ (fun e ↦ (E.sourceSolution Yc σ (s e) (Φ e) (AdF1 (k e)⁻¹ (𝔧 e)) (gaugeRow (k e)⁻¹ (𝔟 e))).val) e₀ := by
    refine analyticAt_sourceSolution (E := E) (Yc := Yc) (σ := σ) (s := s) (Φ := Φ) (𝔧 := fun e ↦ AdF1 (k e)⁻¹ (𝔧 e)) (𝔟 := fun e ↦ gaugeRow (k e)⁻¹ (𝔟 e)) (e₀ := e₀) hc₁₂ h h𝔟 hmem hU hs hUa hKa hψa hpa (fun μ x hx ↦ ?_) fun c hc ↦ ?_
    · exact analyticAt_Ad_inv (k := fun e ↦ k e x) (X := fun e ↦ 𝔧 e μ x) (hka x hx) (h𝔧a μ x hx)
    · have hr : c.1.2.1 ∈ region T m n Yc σ := zSigma_subset_region hc
      have hx : BlockFormDirichlet.LayerBump.initialFine T c ∈ YSigma (S := T) m n Yc σ := by
        change T.ef (BlockFormDirichlet.LayerBump.initialFine T c) ∈ region T m n Yc σ
        rwa [BlockFormDirichlet.LayerBump.ef_initialFine]
      exact analyticAt_Ad_inv (k := fun e ↦ k e (BlockFormDirichlet.LayerBump.initialFine T c)) (X := fun e ↦ 𝔟 e c) (hka _ hx) (h𝔟a c hr)
  refine ⟨hsm, AnalyticAt.pi fun μ ↦ AnalyticAt.pi fun x ↦ ?_⟩
  have hx₁ : AnalyticAt ℂ (fun e ↦ (E.sourceSolution Yc σ (s e) (Φ e) (AdF1 (k e)⁻¹ (𝔧 e)) (gaugeRow (k e)⁻¹ (𝔟 e))).val μ x) e₀ := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 H μ) x
  by_cases hx : x ∈ YSigma (S := T) m n Yc σ
  · have hk : AnalyticAt ℂ (fun e ↦ (k e x : Matrix (Fin N) (Fin N) ℂ)) e₀ := hka x hx
    exact (hk.fun_mul hx₁).fun_mul hk.val_units_inv
  · refine (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun e ↦ ?_)
    change (0 : Matrix (Fin N) (Fin N) ℂ) = Ad (k e x) ((E.sourceSolution Yc σ (s e) (Φ e) (AdF1 (k e)⁻¹ (𝔧 e)) (gaugeRow (k e)⁻¹ (𝔟 e))).val μ x)
    rw [sourceSolution_apply_eq_zero hx μ, Ad, mul_zero, zero_mul]

end ParameterFamilies

/-! ### The field on the cubes -/

namespace DomainSeq

variable {C : CubeSystem} {e₁ R n : ℕ} {he : e₁ ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e₁ he R} {hn : n ≤ C.k} {κ : ℝ} {hG : G.LieInput} {E : ParameterFamilies D.toSeqDom hG C.eM n κ}
  {A₀ B : Finset (C.pi n hn).Idx} {s₁ : (C.pi n hn).Idx → ℂ} {s : 𝓔 → (C.pi n hn).Idx → ℂ} {F : 𝓔 → PairFrame N C.size} {𝔧 : 𝓔 → Form1 N C.size} {𝔟 : 𝓔 → LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ} {e₀ : 𝓔}

omit [NeZero N] in
/-- **The frame, the source, and the data on the torus are holomorphic** on the cubes of a parameter which lives on the cubes of `B`, if they are so on the cubes of `B` and of the centre (Core, `def:chain-fields`). -/
theorem analyticAt_toQuad (hs₁ : CubeSystem.IsCubeParameters κ A₀ B s₁)
    (hWa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ ((F e).config μ x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hKa : ∀ μ ν x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀)
    (hψa : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ (F e).p μ x) e₀)
    (hka : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ ((F e).gauge x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (h𝔧a : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ 𝔧 e μ x) e₀)
    (h𝔟a : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    (∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ (((F e).toQuad D).U ν y : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧
      (∀ ν ρ y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) →
        y + unit _ ν + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).K ν ρ y) e₀) ∧
      (∀ y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)), AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).ψ y) e₀) ∧
      (∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).p ν y) e₀) ∧
      (∀ y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)), AnalyticAt ℂ (fun e ↦ ((F e).toGauge D y : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧
      (∀ ν y, D.toSeqDom.ef y ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ Form1.cast D.size_eq_N0 (𝔧 e) ν y) e₀) ∧
      ∀ c : LBond D.toSeqDom, c.1.2.1 ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀ := by
  have hX : CubeSystem.fieldCubes A₀ s₁ ⊆ A₀ ∪ B := hs₁.fieldCubes_subset
  have hY {y : Site (SequenceAverages.N0 D.toSeqDom)} (hy : y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁))) : y.cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (A₀ ∪ B) := by
    rw [ySigma_torusRegion] at hy
    exact CubeGrid.unionSites_mono hX hy
  have hY' {y : Site (SequenceAverages.N0 D.toSeqDom)} {ν : Fin 4} (hy : y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁))) : y.cast D.size_eq_N0.symm + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) := by
    have h₁ : (y + unit _ ν).cast D.size_eq_N0.symm ∈ (C.pi n hn).unionSites (A₀ ∪ B) := hY hy
    rwa [Site.cast_add_unit] at h₁
  refine ⟨fun ν y hy hy' ↦ ?_, fun ν ρ y h₁ h₂ h₃ h₄ ↦ ?_, fun y hy ↦ hψa _ (hY hy), fun ν y hy hy' ↦ ?_, fun y hy ↦ hka _ (hY hy), fun ν y hy ↦ ?_, fun c hc ↦ h𝔟a c (CubeGrid.unionSites_mono hX (centre_mem_of_mem_region hc))⟩
  · refine (hWa ν _ (hY hy) (hY' hy')).congr (.of_forall fun e ↦ ?_)
    change _ = ((F e).config.cast D.size_eq_N0 ν y : Matrix (Fin N) (Fin N) ℂ)
    rw [Config.cast_apply_eq]
  · refine hKa ν ρ _ (hY h₁) (hY' h₂) (hY' h₃) ?_
    have h₅ : (y + unit _ ν).cast D.size_eq_N0.symm + unit _ ρ ∈ (C.pi n hn).unionSites (A₀ ∪ B) := hY' h₄
    rwa [Site.cast_add_unit] at h₅
  · refine (hpa ν _ (hY hy) (hY' hy')).congr (.of_forall fun e ↦ ?_)
    change _ = Form1.cast D.size_eq_N0 (F e).p ν y
    rw [Form1.cast_apply_eq]
  · refine (h𝔧a ν _ (hY hy)).congr (.of_forall fun e ↦ ?_)
    beta_reduce
    rw [Form1.cast_apply_eq]

/-- **Small data and sources stay small near a point of a holomorphic family, for all parameters at once** (Core `def:chain-fields`, `prop:parameter-field`(vii)): if near `e₀` the field is defined for all parameters on the cubes of `B`, and at `e₀` the data and the source are small with the factor `2a` for all of them, then near `e₀` they are small with the factor `a`. -/
theorem eventually_isSmallCubeSource [CompactSpace G.carrier] (hc₁₂ : 0 < E.c₁₂) {a : ℝ} (ha : 0 < a)
    (hdef : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' → D.IsCubeFieldDefined E A₀ s' (F e) B)
    (h𝔟 : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' → D.IsSmallCubeSource E A₀ s' (F e₀) (2 * a) (𝔧 e₀) (𝔟 e₀))
    (hmem : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (A₀ ∪ B) → ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e) c ∈ G.lieC)
    (hWc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → (F e).config μ x ∈ G.complexified)
    (hWa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ ((F e).config μ x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hKa : ∀ μ ν x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀)
    (hψa : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ (F e).p μ x) e₀)
    (hka : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ ((F e).gauge x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (h𝔧a : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ 𝔧 e μ x) e₀)
    (h𝔟a : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀) :
    ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' → D.IsSmallCubeSource E A₀ s' (F e) a (𝔧 e) (𝔟 e) := by
  classical
  -- the sets of the cubes of the parameters are finite in number
  have key : ∀ᶠ e in 𝓝 e₀, ∀ K : Finset (C.pi n hn).Idx, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' → CubeSystem.parameterCubes A₀ s' = K → D.IsSmallCubeSource E A₀ s' (F e) a (𝔧 e) (𝔟 e) := by
    refine eventually_all.2 fun K ↦ ?_
    by_cases hK : ∃ s₁ : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s₁ ∧ CubeSystem.parameterCubes A₀ s₁ = K
    swap
    · exact .of_forall fun _ s' hs' hsK ↦ absurd ⟨s', hs', hsK⟩ hK
    obtain ⟨s₁, hs₁, rfl⟩ := hK
    obtain ⟨hUa', hKa', hψa', hpa', hka', h𝔧a', h𝔟a'⟩ : (∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ (((F e).toQuad D).U ν y : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧
      (∀ ν ρ y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) →
        y + unit _ ν + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).K ν ρ y) e₀) ∧
      (∀ y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)), AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).ψ y) e₀) ∧
      (∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).p ν y) e₀) ∧
      (∀ y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)), AnalyticAt ℂ (fun e ↦ ((F e).toGauge D y : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧
      (∀ ν y, D.toSeqDom.ef y ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ Form1.cast D.size_eq_N0 (𝔧 e) ν y) e₀) ∧
      ∀ c : LBond D.toSeqDom, c.1.2.1 ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀ :=
      analyticAt_toQuad (D := D) (A₀ := A₀) (B := B) (s₁ := s₁) (F := F) (𝔧 := 𝔧) (𝔟 := 𝔟) (e₀ := e₀) hs₁ hWa hKa hψa hpa hka h𝔧a h𝔟a
    have hX : CubeSystem.fieldCubes A₀ s₁ ⊆ A₀ ∪ B := hs₁.fieldCubes_subset
    obtain ⟨P, hP⟩ : ∃ P : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT) → ℂ), P = {t | ∃ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' ∧ CubeSystem.parameterCubes A₀ s' = CubeSystem.parameterCubes A₀ s₁ ∧ t = D.torusParameters s'} := ⟨_, rfl⟩
    have H : ∀ᶠ e in 𝓝 e₀, ∀ t ∈ P, E.IsSmallSource (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) t ((F e).toQuad D) a (AdF1 ((F e).toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (𝔧 e))) (ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e)) := by
      refine ParameterFamilies.eventually_isSmallSource (E := E) (Φ := fun e ↦ (F e).toQuad D) (𝔧 := fun e ↦ AdF1 ((F e).toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (𝔧 e))) (𝔟 := fun e ↦ ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e)) (e₀ := e₀) (P := P) hc₁₂ ha
        ?_ ?_ ?_ ?_ hUa' hKa' hψa' hpa' (fun μ x hx ↦ ?_) fun c hc ↦ ?_
      · filter_upwards [hdef] with e he t ht
        rw [hP] at ht
        obtain ⟨s', hs', hsK, rfl⟩ := ht
        rw [← hsK]
        exact (he s' hs').isDefinedAt
      · intro t ht
        rw [hP] at ht
        obtain ⟨s', hs', hsK, rfl⟩ := ht
        rw [← hsK]
        exact h𝔟 s' hs'
      · filter_upwards [hmem] with e he c hc
        exact he c (CubeGrid.unionSites_mono hX (centre_mem_of_mem_region (ParameterFamilies.zSigma_subset_region hc)))
      · filter_upwards [hWc] with e he ν y hy _
        change (F e).config.cast D.size_eq_N0 ν y ∈ G.complexified
        rw [Config.cast_apply_eq]
        rw [ySigma_torusRegion] at hy
        exact he ν _ (CubeGrid.unionSites_mono hX hy)
      · exact analyticAt_Ad_inv (k := fun e ↦ (F e).toGauge D x) (X := fun e ↦ Form1.cast D.size_eq_N0 (𝔧 e) μ x) (hka' x hx) (h𝔧a' μ x hx)
      · have hr : c.1.2.1 ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) := ParameterFamilies.zSigma_subset_region hc
        have hx : BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) := by
          change D.toSeqDom.ef (BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c) ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁))
          rwa [BlockFormDirichlet.LayerBump.ef_initialFine]
        exact analyticAt_Ad_inv (k := fun e ↦ (F e).toGauge D (BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c)) (X := fun e ↦ 𝔟 e c) (hka' _ hx) (h𝔟a' c hr)
    filter_upwards [H] with e he s' hs' hsK
    have h₁ : D.torusParameters s' ∈ P := by
      rw [hP]
      exact ⟨s', hs', hsK, rfl⟩
    have h₂ : E.IsSmallSource (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) (D.torusParameters s') ((F e).toQuad D) a (AdF1 ((F e).toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (𝔧 e))) (ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e)) := he _ h₁
    rw [← hsK] at h₂
    exact h₂
  exact key.mono fun e he s' hs' ↦ he _ s' hs' rfl

/-- **The field with a source on the cubes is holomorphic along a holomorphic family** (Core `def:chain-fields`, `prop:parameter-field`(iii), (iv), (vii)): let the parameters live on the cubes of `B` near `e₀`, let the field be defined near `e₀` for all parameters of this kind, and let the data and the source be small at `e₀` with the factor `4` for all of them. If the parameters, the frame, the data, and the source are holomorphic at `e₀` on the cubes of `B` and of the centre, then the field is. The parameters may vanish at `e₀` on some of the cubes. -/
theorem analyticAt_paramCubeSourceField [CompactSpace G.carrier] (hc₁₂ : 0 < E.c₁₂)
    (hs : ∀ᶠ e in 𝓝 e₀, CubeSystem.IsCubeParameters κ A₀ B (s e)) (hsa : ∀ i ∈ B, AnalyticAt ℂ (fun e ↦ s e i) e₀)
    (hdef : ∀ᶠ e in 𝓝 e₀, ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' → D.IsCubeFieldDefined E A₀ s' (F e) B)
    (h𝔟 : ∀ s' : (C.pi n hn).Idx → ℂ, CubeSystem.IsCubeParameters κ A₀ B s' → D.IsSmallCubeSource E A₀ s' (F e₀) 4 (𝔧 e₀) (𝔟 e₀))
    (hmem : ∀ᶠ e in 𝓝 e₀, ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (A₀ ∪ B) → ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e) c ∈ G.lieC)
    (hWc : ∀ᶠ e in 𝓝 e₀, ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → (F e).config μ x ∈ G.complexified)
    (hWa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ ((F e).config μ x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (hKa : ∀ μ ν x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ + unit _ ν ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀)
    (hψa : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀)
    (hpa : ∀ μ x, x ∈ (C.pi n hn).unionSites (A₀ ∪ B) → x + unit _ μ ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ (F e).p μ x) e₀)
    (hka : ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ ((F e).gauge x : Matrix (Fin N) (Fin N) ℂ)) e₀)
    (h𝔧a : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (A₀ ∪ B), AnalyticAt ℂ (fun e ↦ 𝔧 e μ x) e₀)
    (h𝔟a : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (A₀ ∪ B) → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀)
    (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun e ↦ D.paramCubeSourceField E A₀ (s e) (F e) (𝔧 e) (𝔟 e) μ x) e₀ := by
  classical
  -- parameters which do not vanish on the cubes of `B`
  obtain ⟨s₁, ht⟩ : ∃ s₁ : (C.pi n hn).Idx → ℂ, s₁ = fun i ↦ if i ∈ B then ((Real.exp κ / 2 : ℝ) : ℂ) else 0 := ⟨_, rfl⟩
  have hexp : 0 < Real.exp κ := Real.exp_pos κ
  have hs₁ : CubeSystem.IsCubeParameters κ A₀ B s₁ := by
    refine ⟨fun i hi _ ↦ ?_, fun i _ ↦ ?_⟩
    · rw [ht]
      exact ite_eq_right hi
    · rw [ht]
      change ‖(if i ∈ B then ((Real.exp κ / 2 : ℝ) : ℂ) else 0)‖ < Real.exp κ
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hexp).le]
        exact half_lt_self hexp
      · rwa [norm_zero]
  have hmemB {i : (C.pi n hn).Idx} (hi : i ∈ B) (hi₀ : i ∉ A₀) : i ∈ CubeSystem.parameterCubes A₀ s₁ := by
    refine CubeSystem.mem_parameterCubes.2 ⟨hi₀, ?_⟩
    rw [ht]
    change (if i ∈ B then ((Real.exp κ / 2 : ℝ) : ℂ) else 0) ≠ 0
    rw [ite_eq_left hi]
    exact Complex.ofReal_ne_zero.2 (half_pos hexp).ne'
  have htor (q : (C.pi n hn).Idx → ℂ) (i : (C.pi n hn).Idx) : D.torusParameters q (C.emb ((C.pi n hn).centre i)) = q i :=
    congrArg q (Scales.gridIndex_emb_centre (S := C.toScales) (CubeSystem.le_of_le_k hn le_rfl : C.eM + n ≤ C.mT + C.k) i)
  have hX : CubeSystem.fieldCubes A₀ s₁ ⊆ A₀ ∪ B := hs₁.fieldCubes_subset
  obtain ⟨hUa', hKa', hψa', hpa', hka', h𝔧a', h𝔟a'⟩ : (∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ (((F e).toQuad D).U ν y : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧
      (∀ ν ρ y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) →
        y + unit _ ν + unit _ ρ ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).K ν ρ y) e₀) ∧
      (∀ y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)), AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).ψ y) e₀) ∧
      (∀ ν y, y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → y + unit _ ν ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ ((F e).toQuad D).p ν y) e₀) ∧
      (∀ y ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)), AnalyticAt ℂ (fun e ↦ ((F e).toGauge D y : Matrix (Fin N) (Fin N) ℂ)) e₀) ∧
      (∀ ν y, D.toSeqDom.ef y ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ Form1.cast D.size_eq_N0 (𝔧 e) ν y) e₀) ∧
      ∀ c : LBond D.toSeqDom, c.1.2.1 ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) → AnalyticAt ℂ (fun e ↦ 𝔟 e c) e₀ :=
    analyticAt_toQuad (D := D) (A₀ := A₀) (B := B) (s₁ := s₁) (F := F) (𝔧 := 𝔧) (𝔟 := 𝔟) (e₀ := e₀) hs₁ hWa hKa hψa hpa hka h𝔧a h𝔟a
  -- the cubes of a parameter on `B` are among those of `s₁`, and the parameter vanishes on the others
  have hsub {s' : (C.pi n hn).Idx → ℂ} (hs' : CubeSystem.IsCubeParameters κ A₀ B s') : D.torusCubes (CubeSystem.parameterCubes A₀ s') ⊆ D.torusCubes (CubeSystem.parameterCubes A₀ s₁) ∧
      ∀ c ∈ D.torusCubes (CubeSystem.parameterCubes A₀ s₁), c ∉ D.torusCubes (CubeSystem.parameterCubes A₀ s') → D.torusParameters s' c = 0 := by
    refine ⟨Finset.image_subset_image fun i hi ↦ ?_, fun c hc hc' ↦ ?_⟩
    · obtain ⟨hi₀, hi⟩ := CubeSystem.mem_parameterCubes.1 hi
      exact hmemB (by_contra fun hiB ↦ hi (hs'.eq_zero i hiB hi₀)) hi₀
    · obtain ⟨i, hi, rfl⟩ : ∃ i ∈ CubeSystem.parameterCubes A₀ s₁, C.emb ((C.pi n hn).centre i) = c := Finset.mem_image.1 hc
      rw [htor s' i]
      by_contra h₃
      exact hc' (Finset.mem_image_of_mem _ (CubeSystem.mem_parameterCubes.2 ⟨(CubeSystem.mem_parameterCubes.1 hi).1, h₃⟩))
  have hd : ∀ᶠ e in 𝓝 e₀, E.IsDefinedAt (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) (D.torusParameters (s e)) ((F e).toQuad D) := by
    filter_upwards [hdef, hs] with e h₁ hse
    have h₂ : E.IsDefinedAt (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) (D.torusParameters s₁) ((F e).toQuad D) := (h₁ s₁ hs₁).isDefinedAt
    exact ⟨h₂.cells, fun c hc ↦ hse.norm_lt _ (gridIndex_notMem_of_mem_torusCubes hc), h₂.lie, h₂.skew, h₂.adm⟩
  have hsa' : ∀ c ∈ D.torusCubes (CubeSystem.parameterCubes A₀ s₁), AnalyticAt ℂ (fun e ↦ D.torusParameters (s e) c) e₀ := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ : ∃ i ∈ CubeSystem.parameterCubes A₀ s₁, C.emb ((C.pi n hn).centre i) = c := Finset.mem_image.1 hc
    have hiB : i ∈ B := by
      by_contra hiB
      exact (CubeSystem.mem_parameterCubes.1 hi).2 (hs₁.eq_zero i hiB (CubeSystem.mem_parameterCubes.1 hi).1)
    exact (hsa i hiB).congr (.of_forall fun e ↦ (htor (s e) i).symm)
  -- the data and the source at `e₀` on all cubes of `B`
  have hsm₀ : E.IsSmallSource (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) (D.torusParameters (s e₀)) ((F e₀).toQuad D) 2 (AdF1 ((F e₀).toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (𝔧 e₀))) (ParameterFamilies.gaugeRow ((F e₀).toGauge D)⁻¹ (𝔟 e₀)) := by
    have h₁ : E.IsSmallSource (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) (D.torusParameters s₁) ((F e₀).toQuad D) 4 (AdF1 ((F e₀).toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (𝔧 e₀))) (ParameterFamilies.gaugeRow ((F e₀).toGauge D)⁻¹ (𝔟 e₀)) := h𝔟 s₁ hs₁
    have h₂ : E.IsSmallSource (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ (s e₀))) (D.torusParameters (s e₀)) ((F e₀).toQuad D) 4 (AdF1 ((F e₀).toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (𝔧 e₀))) (ParameterFamilies.gaugeRow ((F e₀).toGauge D)⁻¹ (𝔟 e₀)) := h𝔟 (s e₀) hs.self_of_nhds
    have h₃ : (E.force (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) (D.torusParameters (s e₀)) ((F e₀).toQuad D) (AdF1 ((F e₀).toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (𝔧 e₀)))).val =
        (E.force (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ (s e₀))) (D.torusParameters (s e₀)) ((F e₀).toQuad D) (AdF1 ((F e₀).toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (𝔧 e₀)))).val :=
      (ParameterFamilies.force_eq_of_subset (E := E) (𝔡 := ParameterFamilies.gaugeRow ((F e₀).toGauge D)⁻¹ (𝔟 e₀)) zero_le_one hd.self_of_nhds (hsub hs.self_of_nhds).1 (hsub hs.self_of_nhds).2).1
    refine ⟨h₁.mem, ?_⟩
    have hreal {X r₁ r₂ f₁ f₂ c : ℝ} (hX : 0 ≤ X) (hf₁ : 0 ≤ f₁) (hr₂ : 0 ≤ r₂) (h₄ : 4 * X * (r₁ + f₁) ≤ c) (h₅ : 4 * X * (r₂ + f₂) ≤ c) : 2 * X * (r₁ + f₂) ≤ c := by
      have h₆ : 0 ≤ X * f₁ := mul_nonneg hX hf₁
      have h₇ : 0 ≤ X * r₂ := mul_nonneg hX hr₂
      linarith only [h₄, h₅, h₆, h₇]
    rw [h₃]
    exact hreal (Real.exp_pos (112 * κ)).le (landauFieldNorm_nonneg _ (fun _ ↦ 1) (fun _ ↦ zero_le_one) _) (retainedTripleSetLayerNorm_nonneg _ (fun _ ↦ 1) (fun _ ↦ zero_le_one) _) h₁.le h₂.le
  obtain ⟨hsm, H⟩ : (∀ᶠ e in 𝓝 e₀, E.IsSmallSource (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) (D.torusParameters (s e)) ((F e).toQuad D) 1 (AdF1 ((F e).toGauge D)⁻¹ (Form1.cast D.size_eq_N0 (𝔧 e))) (ParameterFamilies.gaugeRow ((F e).toGauge D)⁻¹ (𝔟 e))) ∧
      AnalyticAt ℂ (fun e ↦ E.framedSourceSolution (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) (D.torusParameters (s e)) ((F e).toQuad D) ((F e).toGauge D) (Form1.cast D.size_eq_N0 (𝔧 e)) (𝔟 e)) e₀ := by
    refine ParameterFamilies.analyticAt_framedSourceSolution (E := E) (s := fun e ↦ D.torusParameters (s e)) (Φ := fun e ↦ (F e).toQuad D) (k := fun e ↦ (F e).toGauge D) (𝔧 := fun e ↦ Form1.cast D.size_eq_N0 (𝔧 e)) (𝔟 := 𝔟) (e₀ := e₀) hc₁₂ hd hsm₀ ?_ ?_ hsa' hUa' hKa' hψa' hpa' hka' h𝔧a' h𝔟a'
    · filter_upwards [hmem] with e he c hc
      exact he c (CubeGrid.unionSites_mono hX (centre_mem_of_mem_region (ParameterFamilies.zSigma_subset_region hc)))
    · filter_upwards [hWc] with e he ν y hy _
      change (F e).config.cast D.size_eq_N0 ν y ∈ G.complexified
      rw [Config.cast_apply_eq]
      rw [ySigma_torusRegion] at hy
      exact he ν _ (CubeGrid.unionSites_mono hX hy)
  have H₁ : AnalyticAt ℂ (fun e ↦ E.framedSourceSolution (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s₁)) (D.torusParameters (s e)) ((F e).toQuad D) ((F e).toGauge D) (Form1.cast D.size_eq_N0 (𝔧 e)) (𝔟 e) μ (x.cast D.size_eq_N0)) e₀ := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 H μ) (x.cast D.size_eq_N0)
  refine H₁.congr ?_
  filter_upwards [hs, hd, hsm] with e hse hde hsme
  rw [paramCubeSourceField, Form1.cast_apply_eq, ParameterFamilies.framedSourceSolution, ParameterFamilies.framedSourceSolution, ParameterFamilies.sourceSolution_eq_of_subset (E := E) hde (hsub hse).1 (hsub hse).2 hsme]

end DomainSeq

end CoreLean.WilsonLoop

end
