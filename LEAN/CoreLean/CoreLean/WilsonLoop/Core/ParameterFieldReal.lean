module

public import CoreLean.WilsonLoop.Core.LocalisationFamilies
public import CoreLean.WilsonLoop.Core.PairFieldHolomorphic
public import CoreLean.WilsonLoop.Core.RealFieldExpansions
public import CoreLean.WilsonLoop.Core.RealTripleSolution

/-!
# The functions with parameters are real at real pairs and real parameters

Core, `prop:parameter-field`(i) and its use in `prop:chain-real` and `prop:membership-operation`: at a quadruple whose pair is real on `Y(σ)` and at real parameters, the functions `𝓗(s; 𝔟)` and `𝓗_𝔧(s; 𝔟)` have values in `𝔤` for hermitian data and sources with values in `𝔤`. The functions read the pair on `Y(σ)` only, and not the forms `K`, `ψ`, `p` of its second entry. So the configuration may be continued by `1`, and the forms replaced by their hermitian parts, which have the same second entry and are not larger. At such a quadruple the function with its source is the solution of a real triple; the one with another source is so for a small multiple of the source term, and for the source term itself by analytic continuation.

* `ParameterFamilies.areTripleOpsReal`: the operators with real parameters are real.
* `ParameterFamilies.IsDefinedAt.exists_real_samePairOn`: a real quadruple with the same pair.
* `ParameterFamilies.solution_mem_lie`, `ParameterFamilies.field_mem_lie`: **the functions `𝓗(s; 𝔟)` and `𝓗°(s; 𝔟)` are real**.
* `ParameterFamilies.sourceSolution_mem_lie`: **the function `𝓗_𝔧(s; 𝔟)` is real**.
* `DomainSeq.paramCubeField_mem_lie`, `DomainSeq.paramCubeSourceField_mem_lie`: **the same on the cubes of `π_n`, in a frame with a real transformation**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies Filter Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N} {𝔧 : Form1 N (SequenceAverages.N0 T)} {𝔟 : LBond T → Matrix (Fin N) (Fin N) ℂ}

/-- The operators with real parameters are real at a real quadruple. -/
theorem areTripleOpsReal (hE : E.IsReal) (hΦ : Φ.conj = Φ) (hs : ∀ c ∈ σ, (s c).im = 0) : AreTripleOpsReal (S := T) hG (E.operators Yc σ s Φ) := by
  have him : ∀ c, (extendParam σ (fun c ↦ s c) c).im = 0 := fun c ↦ by
    unfold extendParam
    split_ifs with h
    · exact hs c h
    · exact Complex.zero_im
  exact areTripleOpsReal_paramTripleOps hG (ZSigma E.hD m n Yc σ) m n Yc E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT him (fun i ν hν ↦ hE.KH i hΦ ν hν) (fun i ν hν ↦ hE.K₀ i hΦ ν hν)
    (fun i g hg ↦ hE.KT i hΦ (0, 0, g) (fun _ _ _ ↦ G.zero_mem_lie) (fun _ ↦ G.zero_mem_lie) hg)

/-! ### The hermitian parts of the forms -/

omit [NeZero N] in
/-- The hermitian part of a matrix is not larger than the matrix. -/
private theorem norm_hermitianPart_le (X : Matrix (Fin N) (Fin N) ℂ) : ‖(1 / 2 : ℂ) • (X + X.conjTranspose)‖ ≤ ‖X‖ := by
  have h₁ : ‖X + X.conjTranspose‖ ≤ ‖X‖ + ‖X‖ := (norm_add_le _ _).trans_eq (congrArg (‖X‖ + ·) (Matrix.l2_opNorm_conjTranspose X))
  have h₂ : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [norm_smul, h₂]
  linarith only [h₁]

omit [NeZero N] in
/-- The supremum of the hermitian parts of a function is not larger than that of the function. -/
private theorem supIn_hermitianPart_le {ι : Type*} [Finite ι] (f : ι → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) (P : ι → Site (SequenceAverages.N0 T) → Prop) :
    supIn (fun i x ↦ (1 / 2 : ℂ) • (f i x + (f i x).conjTranspose)) P ≤ supIn f P := by
  refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
  · rintro _ ⟨b, hb, rfl⟩
    exact (norm_hermitianPart_le (f b.1 b.2)).trans (le_csSup ((Set.toFinite _).image _).bddAbove ⟨b, hb, rfl⟩)
  · rintro _ ⟨b, -, rfl⟩
    exact norm_nonneg _

omit [NeZero N] in
/-- The Hölder number of the hermitian parts of a function at a unitary configuration is not larger than that of the function. -/
private theorem holdIn_hermitianPart_le {ι : Type*} [Finite ι] (j : ℕ) {U : Config N (SequenceAverages.N0 T)} (hU : LatticeKappa.IsGField G U) (β : ℝ) (f : ι → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ)
    (P : ι → Site (SequenceAverages.N0 T) → Prop) (X : Set (Site (SequenceAverages.N0 T))) :
    holdIn j U β (fun i x ↦ (1 / 2 : ℂ) • (f i x + (f i x).conjTranspose)) P X ≤ holdIn j U β f P X := by
  have hpos : ∀ (g : ι → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ) b, 0 ≤ holdTerm j U β g b := fun g b ↦
    mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _) (norm_nonneg _)
  refine Real.sSup_le ?_ (Real.sSup_nonneg ?_)
  · rintro _ ⟨b, hb, rfl⟩
    refine le_trans ?_ (le_csSup ((holdIdx_finite (S := T) j P X).image _).bddAbove ⟨b, hb, rfl⟩)
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _)
    have hγ : ((U.hol b.2.2.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (hU.hol_mem _)
    have e : Ad (U.hol b.2.2.2) ((1 / 2 : ℂ) • (f b.1 b.2.2.1 + (f b.1 b.2.2.1).conjTranspose)) - (1 / 2 : ℂ) • (f b.1 b.2.1 + (f b.1 b.2.1).conjTranspose) =
        (1 / 2 : ℂ) • ((Ad (U.hol b.2.2.2) (f b.1 b.2.2.1) - f b.1 b.2.1) + (Ad (U.hol b.2.2.2) (f b.1 b.2.2.1) - f b.1 b.2.1).conjTranspose) := by
      rw [Ad_smul, Ad_add, ← smul_sub, Matrix.conjTranspose_sub, SmallFieldDecay.Ad_conjTranspose hγ]
      congr 1
      abel
    rw [e]
    exact norm_hermitianPart_le _
  · rintro _ ⟨b, -, rfl⟩
    exact hpos f b

/-- The quadruple with the hermitian parts of the forms. -/
private def hermitianPart (Φ : Quad T N) : Quad T N where
  U := Φ.U
  K μ ν x := (1 / 2 : ℂ) • (Φ.K μ ν x + (Φ.K μ ν x).conjTranspose)
  ψ x := (1 / 2 : ℂ) • (Φ.ψ x + (Φ.ψ x).conjTranspose)
  p μ x := (1 / 2 : ℂ) • (Φ.p μ x + (Φ.p μ x).conjTranspose)

omit [NeZero N] in
/-- The hermitian parts of the forms lie in the same local domains, at a gauge field. -/
private theorem hermitianPart_mem {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ccube cE γ β : ℝ} {RX : ℕ} (hU : LatticeKappa.IsGField G Φ.U) {q : WalkFamilies.Cube T hM hR} {r : ℕ}
    (h : Φ ∈ QXT (S := T) (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r) : hermitianPart Φ ∈ QXT (S := T) (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r := by
  refine ⟨(qY_U q r (Φ := Φ) (Φ' := hermitianPart Φ) rfl).1 h.1, ?_⟩
  have h₂ := h.2
  unfold QvT at h₂ ⊢
  split_ifs at h₂ ⊢
  · refine ⟨h₂.1, lt_of_le_of_lt ?_ h₂.2⟩
    have hs : 0 ≤ sp T.L T.k q.1 := (Lattices.sp_pos (k := T.k) T.Lpos q.1).le
    have hK := supIn_hermitianPart_le (T := T) (fun i : Fin 4 × Fin 4 ↦ Φ.K i.1 i.2) (plaqIn (enl q 9))
    have hK' := holdIn_hermitianPart_le (T := T) (q.1 : ℕ) hU β (fun i : Fin 4 × Fin 4 ↦ Φ.K i.1 i.2) (plaqIn (enl q 9)) (enl q 9)
    have hψ := supIn_hermitianPart_le (T := T) (fun _ : Unit ↦ Φ.ψ) (siteIn (enl q 9))
    have hψ' := holdIn_hermitianPart_le (T := T) (q.1 : ℕ) hU β (fun _ : Unit ↦ Φ.ψ) (siteIn (enl q 9)) (enl q 9)
    have hp := supIn_hermitianPart_le (T := T) Φ.p (bondIn (enl q 9))
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hK hK') (pow_nonneg hs 2)) (mul_le_mul_of_nonneg_left (add_le_add hψ hψ') (pow_nonneg hs 2))) (mul_le_mul_of_nonneg_left hp (pow_nonneg hs 3))
  · trivial

/-- The second entry of the hermitian parts is the hermitian part of the second entry, at a gauge field. -/
private theorem hermitianPart_J (hU : LatticeKappa.IsGField G Φ.U) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : (hermitianPart Φ).J μ x = (1 / 2 : ℂ) • (Φ.J μ x + (Φ.J μ x).conjTranspose) := by
  have hJ (Ψ : Quad T N) : Ψ.J = fSource (S := T) Ψ.U (Ψ.K, Ψ.ψ, Ψ.p) :=
    (fSource_eq (S := T) Ψ.U Ψ.K Ψ.ψ Ψ.p).symm
  have hv : ((hermitianPart Φ).K, (hermitianPart Φ).ψ, (hermitianPart Φ).p) = (1 / 2 : ℂ) • ((Φ.K, Φ.ψ, Φ.p) + (Φ.conj.K, Φ.conj.ψ, Φ.conj.p)) := rfl
  have h₁ : (hermitianPart Φ).J = fSource (S := T) Φ.U ((1 / 2 : ℂ) • ((Φ.K, Φ.ψ, Φ.p) + (Φ.conj.K, Φ.conj.ψ, Φ.conj.p))) := by
    rw [hJ, hv]
    rfl
  have h₂ : fSource (S := T) Φ.U (Φ.conj.K, Φ.conj.ψ, Φ.conj.p) = Φ.conj.J := by
    have h : Φ.conj.U = Φ.U := conjCfg_of_gauge hU
    rw [hJ Φ.conj, h]
  rw [h₁, map_smul, map_add, h₂, ← hJ Φ]
  change (1 / 2 : ℂ) • (Φ.J μ x + Φ.conj.J μ x) = _
  rw [Quad.J_conj]

/-- **The pair of a quadruple is real on a set of sites**: its configuration has values in `G` on the bonds of the set, and its second entry is hermitian at the interior bonds of the set. Nothing is asked of the forms `K`, `ψ`, `p`. -/
structure _root_.CoreLean.WalkFamilies.Quad.IsRealPairOn (G : GaugeGroup N) (Y : Set (Site (SequenceAverages.N0 T))) (Φ : Quad T N) : Prop where
  U : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → Φ.U μ x ∈ G.carrier
  J : ∀ μ x, RetainedSmallField.IsInteriorBond T Y μ x → (Φ.J μ x).conjTranspose = Φ.J μ x

/-- **A quadruple whose pair is real on `Y(σ)` has there the pair of a quadruple which is real everywhere**, and to which the functions with parameters apply as well: its configuration is continued by `1`, and its forms are replaced by their hermitian parts. -/
theorem IsDefinedAt.exists_real_samePairOn (h : E.IsDefinedAt Yc σ s Φ) (hΦ : Φ.IsRealPairOn G (YSigma (S := T) m n Yc σ)) :
    ∃ Φ' : Quad T N, E.IsDefinedAt Yc σ s Φ' ∧ Φ'.conj = Φ' ∧ LatticeKappa.IsGField G Φ'.U ∧ SamePairOn (YSigma (S := T) m n Yc σ) Φ Φ' := by
  classical
  obtain ⟨Y, hY⟩ : ∃ Y : Set (Site (SequenceAverages.N0 T)), Y = YSigma (S := T) m n Yc σ := ⟨_, rfl⟩
  rw [← hY] at hΦ ⊢
  obtain ⟨V, hV⟩ : ∃ V : Config N (SequenceAverages.N0 T), V = fun μ x ↦ if x ∈ Y ∧ x + unit _ μ ∈ Y then Φ.U μ x else 1 := ⟨_, rfl⟩
  have hVG : LatticeKappa.IsGField G V := fun μ x ↦ by
    rw [hV]
    beta_reduce
    split_ifs with hx
    · exact hΦ.U μ x hx.1 hx.2
    · exact G.carrier.one_mem
  have hVU : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → V μ x = Φ.U μ x := fun μ x hx hx' ↦ by
    rw [hV]
    exact ite_eq_left ⟨hx, hx'⟩
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ Φ₁ : Quad T N, Φ₁ = ⟨V, Φ.K, Φ.ψ, Φ.p⟩ := ⟨_, rfl⟩
  have hU₁ : LatticeKappa.IsGField G Φ₁.U := by rw [hΦ₁]; exact hVG
  have eK : Φ₁.K = Φ.K := by rw [hΦ₁]
  have eψ : Φ₁.ψ = Φ.ψ := by rw [hΦ₁]
  have ep : Φ₁.p = Φ.p := by rw [hΦ₁]
  have hEq : Φ₁.EqOn Φ Y := by
    rw [hΦ₁]
    exact ⟨fun _ _ ↦ rfl, fun μ x hx hx' ↦ ⟨hVU μ x hx hx', rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
  have hJ₁ : ∀ μ x, RetainedSmallField.IsInteriorBond T Y μ x → Φ₁.J μ x = Φ.J μ x := fun μ x hx ↦
    quadJ_congr_interior (Φ := Φ) (Φ' := Φ₁) hx (fun _ _ hy hy' ↦ (hEq.2.1 _ _ hy hy').1) eK eψ ep
  have hconjC {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ G.lieC) : (1 / 2 : ℂ) • (X + X.conjTranspose) ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).add_mem hX (GaugeGroup.conjTranspose_mem_lieC hX))
  have hherm (X : Matrix (Fin N) (Fin N) ℂ) : ((1 / 2 : ℂ) • (X + X.conjTranspose)).conjTranspose = (1 / 2 : ℂ) • (X + X.conjTranspose) := by
    have h₂ : star (1 / 2 : ℂ) = 1 / 2 := by rw [star_div₀, star_one, star_ofNat]
    rw [Matrix.conjTranspose_smul, h₂, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have : Fact (T.IsWide E.ΩD) := ⟨E.isWide⟩
  have hadm₀ : WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) Y Φ := by
    rw [hY]
    exact h.adm
  have hadm : WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) Y Φ₁ := admissible_QXT_eqOn G E.ccube E.cE E.RX E.γ E.β hadm₀ hEq
  refine ⟨hermitianPart Φ₁, ⟨h.cells, h.norm_lt, ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem, fun μ ν x ↦ ?_, fun x ↦ ?_, fun μ x ↦ ?_⟩, fun μ ν x ↦ ?_, ?_⟩, ?_, hU₁, ⟨fun μ x hx hx' ↦ (hEq.2.1 μ x hx hx').1.symm, fun μ x hx ↦ ?_⟩⟩
  · have h₁ : Φ₁.K μ ν x ∈ G.lieC := by rw [eK]; exact h.lie.2.1 μ ν x
    exact hconjC h₁
  · have h₁ : Φ₁.ψ x ∈ G.lieC := by rw [eψ]; exact h.lie.2.2.1 x
    exact hconjC h₁
  · have h₁ : Φ₁.p μ x ∈ G.lieC := by rw [ep]; exact h.lie.2.2.2 μ x
    exact hconjC h₁
  · have h₁ : Φ₁.K μ ν x = -Φ₁.K ν μ x := by rw [eK]; exact h.skew μ ν x
    change (1 / 2 : ℂ) • (Φ₁.K μ ν x + (Φ₁.K μ ν x).conjTranspose) = -((1 / 2 : ℂ) • (Φ₁.K ν μ x + (Φ₁.K ν μ x).conjTranspose))
    rw [h₁, Matrix.conjTranspose_neg, ← neg_add, smul_neg]
  · rw [← hY]
    exact fun q r hq hr hqY ↦ hermitianPart_mem hU₁ (hadm q r hq hr hqY)
  · have h₁ : (fun μ ν x ↦ ((hermitianPart Φ₁).K μ ν x).conjTranspose) = (hermitianPart Φ₁).K := funext fun μ ↦ funext fun ν ↦ funext fun x ↦ hherm _
    have h₂ : (fun x ↦ ((hermitianPart Φ₁).ψ x).conjTranspose) = (hermitianPart Φ₁).ψ := funext fun x ↦ hherm _
    have h₃ : (fun μ x ↦ ((hermitianPart Φ₁).p μ x).conjTranspose) = (hermitianPart Φ₁).p := funext fun μ ↦ funext fun x ↦ hherm _
    have h₄ : conjCfg (hermitianPart Φ₁).U = (hermitianPart Φ₁).U := conjCfg_of_gauge hU₁
    unfold Quad.conj
    rw [h₄, h₁, h₂, h₃]
  · rw [hermitianPart_J hU₁, hJ₁ μ x hx, hΦ.J μ x hx, ← two_smul ℂ, smul_smul]
    norm_num

/-- The compression of a hermitian form has values in `𝔤`. -/
private theorem compress_mem_lie (hG : G.LieInput) (Z : Set (Tor (ellT T.L T.mT))) {J : Form1 N (SequenceAverages.N0 T)} (hJ : ∀ μ x, (J μ x).conjTranspose = J μ x) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 T)) : (retainedTripleCompress (S := T) hG Z J).val μ x ∈ G.lie := by
  refine retained_lie_of_hermitian (retainedTripleFineSpace_mem_lie (S := T) hG Z _ μ x) ?_
  change ((SequenceOperators.bondsOf (T.ef ⁻¹' Z) μ).indicator (fun y ↦ CoreLean.piProj hG (J μ y)) x).conjTranspose =
    (SequenceOperators.bondsOf (T.ef ⁻¹' Z) μ).indicator (fun y ↦ CoreLean.piProj hG (J μ y)) x
  by_cases hx : x ∈ SequenceOperators.bondsOf (T.ef ⁻¹' Z) μ
  · rw [Set.indicator_of_mem hx, ← piProj_conjTranspose, hJ]
  · rw [Set.indicator_of_notMem hx, Matrix.conjTranspose_zero]

/-- The function `𝓗(s; 𝔟)` is real at a quadruple which is real on the whole lattice. -/
private theorem solution_mem_lie_of_conj_eq (hE : E.IsReal) (h : E.IsDefinedAt Yc σ s Φ) (hΦ : Φ.conj = Φ) (hU : LatticeKappa.IsGField G Φ.U) (hs : ∀ c ∈ σ, (s c).im = 0)
    (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (h𝔟R : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c ∈ G.lie) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    (E.solution Yc σ s Φ 𝔟).val μ x ∈ G.lie := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  obtain ⟨-, -, -, -, -, -, -, -, hix, hx, -⟩ := hc h.adm fun c ↦ h.norm_lt c c.prop
  obtain ⟨B', c₄, κ₁, κ', C₇, ha₃, ha₅, h4, -, -, -, -, -, D, -, hFP⟩ := hix
  have hV : HasRealAverages (S := T) G (ZSigma E.hD m n Yc σ) Φ.U := hE.averages Yc σ h.adm hU
  have hop := areTripleOpsReal (Yc := Yc) hE hΦ hs
  have hJ := Quad.J_hermitian_of_conj_eq hΦ
  have hball := hx (rowsOf _ 𝔟) (fun c ↦ h𝔟.mem c.val c.prop) (by simpa only [one_mul] using h𝔟.le)
  rw [ha₃] at h4
  have hsol := tripleSolCan_mem_lie hFP ha₅ h4 hV hop hJ hball.1 hball.2 (fun c ↦ h𝔟R c.val c.prop) (hop.green _ (compress_mem_lie hG (ZSigma E.hD m n Yc σ) hJ)) μ x
  rw [← ha₃] at hsol
  exact hsol

/-- The function `𝓗_𝔧(s; 𝔟)` is real at a quadruple which is real on the whole lattice. -/
private theorem sourceSolution_mem_lie_of_conj_eq (hE : E.IsReal) (h : E.IsDefinedAt Yc σ s Φ) (hΦ : Φ.conj = Φ) (hU : LatticeKappa.IsGField G Φ.U) (hs : ∀ c ∈ σ, (s c).im = 0)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 1 𝔧 𝔟) (h𝔟R : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c ∈ G.lie) (h𝔧R : ∀ μ x, 𝔧 μ x ∈ G.lie) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 T)) : (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val μ x ∈ G.lie := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ s c) _ h.lie h.skew
  have hskew := h.skew
  have hlie := h.lie
  rw [Quad.move_zero_eq] at hc
  obtain ⟨-, -, -, -, -, -, hvii, -, hix, hx, -⟩ := hc h.adm fun c ↦ h.norm_lt c c.prop
  obtain ⟨-, -, han, -⟩ := hvii
  obtain ⟨B', c₄, κ₁, κ', C₇, ha₃, ha₅, h4, -, -, -, -, -, D, -, hFP⟩ := hix
  have hV : HasRealAverages (S := T) G (ZSigma E.hD m n Yc σ) Φ.U := hE.averages Yc σ h.adm hU
  have hop := areTripleOpsReal (Yc := Yc) hE hΦ hs
  have hJ := Quad.J_hermitian_of_conj_eq hΦ
  obtain ⟨f, hf⟩ : ∃ f, f = E.force Yc σ s Φ 𝔧 := ⟨_, rfl⟩
  have hfR : ∀ μ x, f.val μ x ∈ G.lie := by
    rw [hf]
    exact hop.green _ (retainedTripleCompress_mem_lie (S := T) hG (ZSigma E.hD m n Yc σ) h𝔧R)
  have hmem : ∀ c : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ), rowsOf _ 𝔟 c ∈ G.lieC := fun c ↦ h𝔟.mem c.val c.prop
  have hle := h𝔟.le
  rw [one_mul, ← hf] at hle
  have hn₀ : 0 ≤ landauFieldNorm (S := T) Φ.U (fun _ ↦ 1) f.val := landauFieldNorm_nonneg (S := T) Φ.U (fun _ ↦ 1) (fun _ ↦ zero_le_one) f.val
  have hE₀ : 0 < Real.exp (112 * κ) := Real.exp_pos _
  have hball := (hx (rowsOf _ 𝔟) hmem ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn₀) hE₀.le).trans hle)).1
  rw [ha₃] at h4
  obtain ⟨F, hF⟩ : ∃ F : ℂ → retainedTripleFineSpace (S := T) hG (ZSigma E.hD m n Yc σ),
    F = fun z ↦ paramFieldSrc hG m n Yc σ E.ωH E.KH E.ω₀ E.K₀ E.ωT E.KT E.a₃ E.a₅ (extendParam σ fun c ↦ s c) Φ (rowsOf _ 𝔟) (z • f) := ⟨_, rfl⟩
  have hone : E.sourceSolution Yc σ s Φ 𝔧 𝔟 = F 1 := by
    rw [hF]
    beta_reduce
    rw [one_smul, hf]
    rfl
  rw [hone]
  refine mem_lie_of_line hG (g := fun z : ℂ ↦ (F z).val μ x) (A := (1 : ℂ)) (fun t h₀ h₁ ↦ ?_) ?_
  · -- holomorphy on the segment
    have hsmall : Real.exp (112 * κ) * (retainedTripleSetLayerNorm (ZSigma E.hD m n Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔟) + landauFieldNorm (S := T) Φ.U (fun _ ↦ 1) ((t : ℂ) • f).val) ≤ E.c₁₂ := by
      have h₂ := landauFieldNorm_smul_le (S := T) Φ.U (fun _ ↦ 1) (t : ℂ) f.val
      rw [Complex.norm_real, Real.norm_of_nonneg h₀] at h₂
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h₂.trans (mul_le_of_le_one_left hn₀ h₁))) hE₀.le).trans hle
    have hw := han ℂ 0 0 0 ((ContinuousLinearMap.id ℂ ℂ).smulRight f) (fun w ↦ by rw [_root_.zero_apply, add_zero]; exact hlie)
      (fun w μ ν x ↦ by rw [_root_.zero_apply, add_zero]; exact hskew μ ν x) (rowsOf _ 𝔟) ((t : ℂ) • f) hmem hsmall
    have hFw : AnalyticAt ℂ (fun w : ℂ ↦ F ((t : ℂ) + w)) 0 := by
      refine hw.congr (Eventually.of_forall fun w ↦ ?_)
      rw [hF]
      simp only [_root_.zero_apply, add_zero, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, add_smul, Quad.move_zero_eq]
    have hFt : AnalyticAt ℂ F (t : ℂ) := by
      have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - (t : ℂ)) (t : ℂ) := analyticAt_id.sub analyticAt_const
      refine (hFw.comp_of_eq hsub (sub_self _)).congr (Eventually.of_forall fun z ↦ ?_)
      change F ((t : ℂ) + (z - (t : ℂ))) = F z
      rw [add_sub_cancel]
    rw [smul_eq_mul, mul_one]
    have hval : AnalyticAt ℂ (fun z ↦ (F z).val) (t : ℂ) := ((retainedTripleFineSpace (S := T) hG (ZSigma E.hD m n Yc σ)).subtypeL.analyticAt _).comp hFt
    exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hval μ) x
  · -- reality near zero
    have hsize : ∀ᶠ t : ℝ in 𝓝 0, |t| * landauFieldNorm (S := T) Φ.U (fun _ ↦ 1) f.val < E.a₅ / 4 := by
      have hcont : Continuous fun t : ℝ ↦ |t| * landauFieldNorm (S := T) Φ.U (fun _ ↦ 1) f.val := continuous_abs.mul continuous_const
      exact hcont.continuousAt.eventually_lt continuousAt_const (by rw [abs_zero, zero_mul]; linarith only [ha₅])
    refine hsize.mono fun t ht ↦ ?_
    have h₂ := landauFieldNorm_smul_le (S := T) Φ.U (fun _ ↦ 1) (t : ℂ) f.val
    rw [Complex.norm_real, Real.norm_eq_abs] at h₂
    have hsol := tripleSolCan_mem_lie (f := (t : ℂ) • f) hFP ha₅ h4 hV hop hJ hball (h₂.trans ht.le) (fun c ↦ h𝔟R c.val c.prop) (fun μ x ↦ G.smul_mem_lie (hfR μ x) t) μ x
    rw [← ha₃] at hsol
    rw [smul_eq_mul, mul_one, hF]
    exact hsol

/-- **The function `𝓗(s; 𝔟)` is real** at a quadruple whose pair is real on `Y(σ)`, real parameters, and hermitian data. -/
theorem solution_mem_lie [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hE : E.IsReal) (hJ : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ) (hΦ : Φ.IsRealPairOn G (YSigma (S := T) m n Yc σ)) (hs : ∀ c ∈ σ, (s c).im = 0) (h𝔟 : E.IsSmallData Yc σ 1 𝔟)
    (h𝔟R : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → (𝔟 c).conjTranspose = 𝔟 c) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : (E.solution Yc σ s Φ 𝔟).val μ x ∈ G.lie := by
  obtain ⟨Φ', h', hconj, hU, hEq⟩ := h.exists_real_samePairOn hΦ
  rw [hJ.solution_eq h h' hEq (fun μ x hx hx' ↦ G.carrier_le_complexified (hΦ.U μ x hx hx')) (fun _ _ ↦ rfl) h𝔟 h𝔟 fun _ _ ↦ rfl]
  exact solution_mem_lie_of_conj_eq hE h' hconj hU hs h𝔟 (fun c hc ↦ retained_lie_of_hermitian (h𝔟.mem c hc) (h𝔟R c hc)) μ x

/-- **The field `𝓗°(s; 𝔟)` is real** at a quadruple whose pair is real on `Y(σ)`, real parameters, and hermitian data. -/
theorem field_mem_lie [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hE : E.IsReal) (hJ : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ) (hΦ : Φ.IsRealPairOn G (YSigma (S := T) m n Yc σ)) (hs : ∀ c ∈ σ, (s c).im = 0) (h𝔟 : E.IsSmallData Yc σ 1 𝔟)
    (h𝔟R : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → (𝔟 c).conjTranspose = 𝔟 c) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : E.field Yc σ s Φ 𝔟 μ x ∈ G.lie := by
  have h₁ := solution_mem_lie hE hJ h hΦ hs h𝔟 h𝔟R μ x
  have h₀ := solution_mem_lie (𝔟 := 0) hE hJ h hΦ hs (h𝔟.zero zero_le_one) (fun _ _ ↦ Matrix.conjTranspose_zero) μ x
  rw [field, Pi.sub_apply, Pi.sub_apply, sub_eq_add_neg]
  exact hG.add_mem _ h₁ _ (G.neg_mem_lie h₀)

/-- **The function `𝓗_𝔧(s; 𝔟)` is real** at a quadruple whose pair is real on `Y(σ)`, real parameters, hermitian data, and a source with values in `𝔤`; the source is read on `Y(σ)` only. -/
theorem sourceSolution_mem_lie [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hE : E.IsReal) (hJ : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ) (hΦ : Φ.IsRealPairOn G (YSigma (S := T) m n Yc σ)) (hs : ∀ c ∈ σ, (s c).im = 0) (h𝔟 : E.IsSmallSource Yc σ s Φ 1 𝔧 𝔟)
    (h𝔟R : ∀ c : LBond T, c.1.2.1 ∈ ZSigma E.hD m n Yc σ → (𝔟 c).conjTranspose = 𝔟 c) (h𝔧R : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → 𝔧 μ x ∈ G.lie) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 T)) : (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val μ x ∈ G.lie := by
  classical
  obtain ⟨Φ', h', hconj, hU, hEq⟩ := h.exists_real_samePairOn hΦ
  obtain ⟨𝔧', h𝔧'⟩ : ∃ 𝔧' : Form1 N (SequenceAverages.N0 T), 𝔧' = fun μ x ↦ if x ∈ YSigma (S := T) m n Yc σ then 𝔧 μ x else 0 := ⟨_, rfl⟩
  have hj : ∀ μ x, T.ef x ∈ region T m n Yc σ → 𝔧 μ x = 𝔧' μ x := fun μ x hx ↦ by
    rw [h𝔧']
    exact (ite_eq_left (show x ∈ YSigma (S := T) m n Yc σ from hx)).symm
  have hjR : ∀ μ x, 𝔧' μ x ∈ G.lie := fun μ x ↦ by
    rw [h𝔧']
    dsimp only
    split_ifs with hx
    · exact h𝔧R μ x hx
    · exact G.zero_mem_lie
  obtain ⟨hsm, hsol⟩ := hJ.isSmallSource_and_sourceSolution_eq h h' hEq (fun μ x hx hx' ↦ G.carrier_le_complexified (hΦ.U μ x hx hx')) (fun _ _ ↦ rfl) h𝔟
  have h𝔟' : E.IsSmallSource Yc σ s Φ' 1 𝔧' 𝔟 := by
    refine ⟨hsm.mem, ?_⟩
    rw [← force_congr h' h' ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) hj]
    exact hsm.le
  rw [hsol 𝔧' 𝔟 hj h𝔟' fun _ _ ↦ rfl]
  exact sourceSolution_mem_lie_of_conj_eq hE h' hconj hU hs h𝔟' (fun c hc ↦ retained_lie_of_hermitian (h𝔟.mem c hc) (h𝔟R c hc)) hjR μ x

end CoreLean.WilsonLoop.ParameterFamilies

/-! ### On the cubes of `π_n` -/

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ}

/-- **The pair of a frame is real on a set of sites, and so is the frame's transformation**: the configuration and the transformation have values in `G`, and the second entry of the pair is hermitian at the interior bonds of the set. Nothing is asked of the forms of the frame. -/
structure PairFrame.IsRealPairOn {m : ℕ} [NeZero m] (G : GaugeGroup N) (a : ℂ) (X : Finset (Site m)) (F : PairFrame N m) : Prop where
  config : ∀ μ x, x ∈ X → x + unit m μ ∈ X → F.config μ x ∈ G.carrier
  entry : ∀ b ∈ innerBondsIn X, (F.pairEntry a b.1 b.2).conjTranspose = F.pairEntry a b.1 b.2
  gauge : ∀ x ∈ X, F.gauge x ∈ G.carrier

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {E : ParameterFamilies D.toSeqDom hG C.eM n κ} {A₀ B : Finset (C.pi n hn).Idx} {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size} {𝔧 : Form1 N C.size}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

omit [NeZero N] in
/-- The pair of the quadruple of a frame is real on `Y(σ)`, if that of the frame is real on the cubes of the field. -/
private theorem isRealPairOn_toQuad (hF : F.IsRealPairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s))) :
    (F.toQuad D).IsRealPairOn G (YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))) := by
  rw [ySigma_torusRegion]
  refine ⟨fun μ x hx hx' ↦ ?_, fun μ x hx ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, Site.cast_add_unit] at hx'
    change F.config.cast D.size_eq_N0 μ x ∈ G.carrier
    rw [Config.cast_apply_eq]
    exact hF.config μ _ hx hx'
  · have h₁ := congrFun₂ (PairFrame.pairEntry_eq_cast D F) μ x
    rw [Form1.cast_apply_eq] at h₁
    have h₂ : (F.toQuad D).J μ x = Ad (F.toGauge D x)⁻¹ (F.pairEntry (C.spacing 0 : ℂ) μ (x.cast D.size_eq_N0.symm)) := by
      rw [h₁]
      exact (Ad_inv_Ad _ _).symm
    have hk : (F.toGauge D x)⁻¹ ∈ G.carrier := G.carrier.inv_mem (hF.gauge _ hx.1.1)
    rw [h₂]
    exact SFBounds.Ad_herm (G.unitary _ hk) (hF.entry (μ, x.cast D.size_eq_N0.symm) (mem_innerBondsIn_of_isInteriorBond hx))

private theorem torusParameters_im (hs : ∀ i ∉ A₀, (s i).im = 0) (c : Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) (hc : c ∈ D.torusCubes (CubeSystem.parameterCubes A₀ s)) : (D.torusParameters s c).im = 0 :=
  hs _ (gridIndex_notMem_of_mem_torusCubes hc)

/-- The transforms of hermitian data by the inverse of a real frame are hermitian. -/
private theorem gaugeRow_conjTranspose (hF : F.IsRealPairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)))
    (h𝔟R : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) → (𝔟 c).conjTranspose = 𝔟 c) (c : LBond D.toSeqDom)
    (hc : c.1.2.1 ∈ ZSigma E.hD C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))) :
    (ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c).conjTranspose = ParameterFamilies.gaugeRow (F.toGauge D)⁻¹ 𝔟 c := by
  have hr := ParameterFamilies.zSigma_subset_region hc
  have hx : BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c ∈ YSigma (S := D.toSeqDom) C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s)) := by
    change D.toSeqDom.ef (BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c) ∈ ParameterFamilies.region D.toSeqDom C.eM n (D.torusRegion A₀) (D.torusCubes (CubeSystem.parameterCubes A₀ s))
    rwa [BlockFormDirichlet.LayerBump.ef_initialFine]
  rw [ySigma_torusRegion] at hx
  have hk : (F.gauge ((BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c).cast D.size_eq_N0.symm))⁻¹ ∈ G.carrier := G.carrier.inv_mem (hF.gauge _ hx)
  change (Ad (F.gauge ((BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c).cast D.size_eq_N0.symm))⁻¹ (𝔟 c)).conjTranspose = Ad (F.gauge ((BlockFormDirichlet.LayerBump.initialFine D.toSeqDom c).cast D.size_eq_N0.symm))⁻¹ (𝔟 c)
  rw [SFBounds.Ad_herm (G.unitary _ hk) (h𝔟R c (centre_mem_of_mem_region hr))]

/-- **The field `𝓗°(s; 𝔟)` on the cubes is real** (Core `prop:parameter-field`(i), for the fields of `def:chain-fields`): at a frame of a pair which is real on the cubes of the field, real parameters, and data which are hermitian at the bonds of the layers which begin in these cubes. -/
theorem paramCubeField_mem_lie [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hE : E.IsReal) (hJ : E.IsPairFunction) (h : D.IsCubeFieldDefined E A₀ s F B) (hF : F.IsRealPairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s))) (hs : ∀ i ∉ A₀, (s i).im = 0)
    (h𝔟 : D.IsSmallCubeData E A₀ s F 1 𝔟) (h𝔟R : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) →
      (𝔟 c).conjTranspose = 𝔟 c) (μ : Fin 4) (x : Site C.size) : D.paramCubeField E A₀ s F 𝔟 μ x ∈ G.lie := by
  by_cases hx : x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)
  · rw [paramCubeField, Form1.cast_apply_eq]
    refine GaugeGroup.Ad_mem_lie ?_ (ParameterFamilies.field_mem_lie hE hJ h.isDefinedAt (isRealPairOn_toQuad hF) (torusParameters_im hs) h𝔟 (gaugeRow_conjTranspose hF h𝔟R) μ _)
    change F.gauge _ ∈ G.carrier
    rw [Site.cast_cast, Site.cast_rfl]
    exact hF.gauge x hx
  · rw [paramCubeField_apply_eq_zero hx]
    exact G.zero_mem_lie

/-- **The function `𝓗_𝔧(s; 𝔟)` with a source on the cubes is real** (Core `prop:parameter-field`(i), (vii), for the third field of `def:chain-fields`): as `paramCubeField_mem_lie`, for a source with values in `𝔤` on the cubes of the field. -/
theorem paramCubeSourceField_mem_lie [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hE : E.IsReal) (hJ : E.IsPairFunction) (h : D.IsCubeFieldDefined E A₀ s F B) (hF : F.IsRealPairOn G (C.spacing 0 : ℂ) ((C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s))) (hs : ∀ i ∉ A₀, (s i).im = 0)
    (h𝔟 : D.IsSmallCubeSource E A₀ s F 1 𝔧 𝔟) (h𝔟R : ∀ c : LBond D.toSeqDom, (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s) →
      (𝔟 c).conjTranspose = 𝔟 c) (h𝔧R : ∀ μ, ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), 𝔧 μ x ∈ G.lie) (μ : Fin 4) (x : Site C.size) :
    D.paramCubeSourceField E A₀ s F 𝔧 𝔟 μ x ∈ G.lie := by
  by_cases hx : x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)
  · rw [paramCubeSourceField, Form1.cast_apply_eq]
    refine GaugeGroup.Ad_mem_lie ?_ (ParameterFamilies.sourceSolution_mem_lie hE hJ h.isDefinedAt (isRealPairOn_toQuad hF) (torusParameters_im hs) h𝔟 (gaugeRow_conjTranspose hF h𝔟R) ?_ μ _)
    · change F.gauge _ ∈ G.carrier
      rw [Site.cast_cast, Site.cast_rfl]
      exact hF.gauge x hx
    · intro ν y hy
      rw [ySigma_torusRegion] at hy
      change Ad ((F.gauge (y.cast D.size_eq_N0.symm))⁻¹) (Form1.cast D.size_eq_N0 𝔧 ν y) ∈ G.lie
      rw [Form1.cast_apply_eq]
      exact GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hF.gauge _ hy)) (h𝔧R ν _ hy)
  · rw [paramCubeSourceField_apply_eq_zero hx]
    exact G.zero_mem_lie

end DomainSeq

end CoreLean.WilsonLoop

end

end
