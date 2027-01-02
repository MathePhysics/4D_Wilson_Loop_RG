module

public import CoreLean.VW3b2
public import CoreLean.WilsonLoop.Core.ParameterFamilySecondEntry

/-!
# Two frames of one pair with a complex transition

The fields with parameters are formed at a quadruple `(U, K, ψ, p)` and returned from its frame.
By `ParameterFamilySecondEntry` they do not depend on the frame if the transition of the two frames
has values in `G`.  The frames of the second and the third link of a chain contain the
transformations of the links, and for two formations of one complex pair these differ by a
transformation with values in `Gᶜ`.  Here the transition is complex, with `‖Ad_u‖ ≤ 16`.

The first quadruple is transported by the transition `u`.  Its configuration is then that of the
second quadruple on `Y(σ)`, so that the conditions on the configuration hold.  The bounds of the
three forms grow at most by the factor `16`, since the transports in the Hölder quotients change
with the configuration.  It is therefore enough that the first quadruple is admissible for `γ / 16`.

## Main statements

* `vxSize_complexGauge_le`: the size of the second entry grows at most by the factor of `Ad_u`.
* `admissible_QXT_complexGauge`: the transported quadruple is admissible.
* `ParameterFamilies.IsPairFunction.framedField_eq_of_complex`,
  `.framedSourceSolution_eq_of_complex`: the functions in a frame are the same in two frames of one
  pair with a complex transition.

## References

* Core, the comparison of two formations after `prop:membership-operation`; `lem:vertex-walks`,
  `lem:second-entry`(i), `prop:parameter-field`(iv), (vi), (vii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The local domains -/

section Domains

variable {S : SeqDom} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : ℝ}

/-- The supremum of a family of matrices grows at most by the bound of `Ad_u`. -/
theorem supIn_complexGauge_le {ι : Type*} [Finite ι] (hA : 0 ≤ A)
    (f : ι → Site (SequenceAverages.N0 S) → Mat) (P : ι → Site (SequenceAverages.N0 S) → Prop)
    (hu : ∀ i x, P i x → ∀ Z : Mat, ‖Ad (u x) Z‖ ≤ A * ‖Z‖) :
    supIn (fun i x ↦ Ad (u x) (f i x)) P ≤ A * supIn f P := by
  refine Real.sSup_le ?_ (mul_nonneg hA (supIn_nonneg f P))
  rintro _ ⟨⟨i, x⟩, hP, rfl⟩
  exact (hu i x hP (f i x)).trans (mul_le_mul_of_nonneg_left (le_supIn f P hP) hA)

/-- The Hölder quotients along paths grow at most by the bound of `Ad_u`, for the transports of the
transformed configuration. -/
theorem holdIn_complexGauge_le {ι : Type*} [Finite ι] (hA : 0 ≤ A) (j : ℕ)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (f : ι → Site (SequenceAverages.N0 S) → Mat)
    (P : ι → Site (SequenceAverages.N0 S) → Prop) (X : Set (Site (SequenceAverages.N0 S)))
    (hu : ∀ i x, P i x → ∀ Z : Mat, ‖Ad (u x) Z‖ ≤ A * ‖Z‖) :
    holdIn j (U.gauge u) β (fun i x ↦ Ad (u x) (f i x)) P X ≤ A * holdIn j U β f P X := by
  refine Real.sSup_le ?_ (mul_nonneg hA (holdIn_nonneg (β := β) j U f P X))
  rintro _ ⟨a, ha, rfl⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_holdIn (β := β) j U f P X ha) hA)
  obtain ⟨hP, -, -, -, ⟨hpath, hend, -⟩, -⟩ := ha
  obtain ⟨hch, hpe⟩ := WalkFamilies.isPath_chain a.2.2.2 a.2.1 hpath
  have hhol : (U.gauge u).hol a.2.2.2 = u a.2.1 * U.hol a.2.2.2 * (u a.2.2.1)⁻¹ := by
    have h := RegularAverages.hol_gauge U u a.2.2.2 a.2.1 hch
    rwa [← hpe, hend] at h
  have e : Ad ((U.gauge u).hol a.2.2.2) (Ad (u a.2.2.1) (f a.1 a.2.2.1)) - Ad (u a.2.1) (f a.1 a.2.1) =
      Ad (u a.2.1) (Ad (U.hol a.2.2.2) (f a.1 a.2.2.1) - f a.1 a.2.1) := by
    rw [hhol, Ad_mul, Ad_mul, ← Ad_mul ((u a.2.2.1)⁻¹), inv_mul_cancel, Ad_one, Ad_sub]
  have hc : 0 ≤ ((Blocks.d1 a.2.1 a.2.2.1 : ℝ) / (S.L : ℝ) ^ j) ^ (-β) :=
    Real.rpow_nonneg (by positivity) _
  change _ * ‖Ad ((U.gauge u).hol a.2.2.2) (Ad (u a.2.2.1) (f a.1 a.2.2.1)) - Ad (u a.2.1) (f a.1 a.2.1)‖ ≤
    A * (_ * ‖Ad (U.hol a.2.2.2) (f a.1 a.2.2.1) - f a.1 a.2.1‖)
  rw [e, mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hu a.1 a.2.1 hP _) hc

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **The size of the second entry grows at most by the bound of `Ad_u`** (Core, `lem:vertex-walks`,
with the transports of `eq:holder`). -/
theorem vxSize_complexGauge_le (hA : 0 ≤ A) (q : Cube S hM hR) (β : ℝ) (Φ : Quad S N)
    (hu : ∀ x ∈ enl q 9, ∀ Z : Mat, ‖Ad (u x) Z‖ ≤ A * ‖Z‖) :
    vxSize q β (Φ.gauge u) ≤ A * vxSize q β Φ := by
  have hs : 0 < sp S.L S.k q.1 := SeqDom.sp_pos S.Lpos q.1
  have hK := supIn_complexGauge_le (u := u) hA (fun i : Fin 4 × Fin 4 ↦ Φ.K i.1 i.2) (plaqIn (enl q 9))
    fun _ x hx ↦ hu x hx.1
  have hK' := holdIn_complexGauge_le (u := u) hA q.1 Φ.U β (fun i : Fin 4 × Fin 4 ↦ Φ.K i.1 i.2)
    (plaqIn (enl q 9)) (enl q 9) fun _ x hx ↦ hu x hx.1
  have hψ := supIn_complexGauge_le (u := u) hA (fun _ : Unit ↦ Φ.ψ) (siteIn (enl q 9)) fun _ x hx ↦ hu x hx
  have hψ' := holdIn_complexGauge_le (u := u) hA q.1 Φ.U β (fun _ : Unit ↦ Φ.ψ) (siteIn (enl q 9)) (enl q 9)
    fun _ x hx ↦ hu x hx
  have hp := supIn_complexGauge_le (u := u) hA Φ.p (bondIn (enl q 9)) fun _ x hx ↦ hu x hx.1
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hK hK') (pow_pos hs 2).le
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hψ hψ') (pow_pos hs 2).le
  have h₃ := mul_le_mul_of_nonneg_left hp (pow_pos hs 3).le
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  unfold vxSize
  ring

omit [NeZero N] in
/-- "Small on `□̃^m`" reads the configuration on the bonds of `□̃^m` only. -/
theorem qSmall_of_eqOn {c : ℝ} {m : ℕ} {q : Cube S hM hR} {Φ Φ' : Quad S N}
    (h : ∀ μ x, x ∈ enl q m → x + unit _ μ ∈ enl q m → Φ'.U μ x = Φ.U μ x)
    (hΦ : Φ ∈ QSmall G c m q) : Φ' ∈ QSmall G c m q := by
  obtain ⟨α, α₁, h₀, h₁, hc, U₀, B, hU, hs⟩ := hΦ
  exact ⟨α, α₁, h₀, h₁, hc, U₀, B, fun μ x hx hx' ↦ (h μ x hx hx').trans (hU μ x hx hx'), hs⟩

/-- **The transport of an admissible quadruple by a complex transformation is admissible** (Core, the
comparison of two formations after `prop:membership-operation`): if its configuration on `Y` is that
of an admissible quadruple, if `‖Ad_u‖ ≤ A` on `Y`, and if the quadruple is admissible for `γ'` with
`A γ' ≤ γ`. -/
theorem admissible_QXT_complexGauge {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD}
    [Fact (S.IsWide ΩD)] {RW RX : ℕ} {ccube cE c' cE' γ γ' β : ℝ}
    {Y : Set (Site (SequenceAverages.N0 S))} {Φ Φ' : Quad S N} (hA : 0 < A) (hγ : A * γ' ≤ γ)
    (h : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) G c' cE' RX γ' β) Y Φ)
    (h' : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Y Φ')
    (hU : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → (Φ.gauge u).U μ x = Φ'.U μ x)
    (hu : ∀ x ∈ Y, ∀ Z : Mat, ‖Ad (u x) Z‖ ≤ A * ‖Z‖) :
    WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) Y (Φ.gauge u) := by
  intro q r hq hr hqY
  obtain ⟨-, h₂⟩ := h q r hq hr hqY
  obtain ⟨h₁', h₂'⟩ := h' q r hq hr hqY
  have hs {c : ℝ} {m : ℕ} (hm : m ≤ r + 9) (hΦ : Φ' ∈ QSmall G c m q) : Φ.gauge u ∈ QSmall G c m q :=
    qSmall_of_eqOn (fun μ x hx hx' ↦ hU μ x (hqY (enl_mono q hm hx)) (hqY (enl_mono q hm hx'))) hΦ
  refine ⟨?_, ?_⟩
  · unfold QY at h₁' ⊢
    split_ifs at h₁' ⊢ with h0 hX
    · exact ⟨hs (by omega) h₁'.1, hs (by omega) h₁'.2⟩
    · exact hs (by omega) h₁'
    · exact Set.mem_univ _
  · unfold QvT at h₂ h₂' ⊢
    split_ifs at h₂ h₂' ⊢ with h0
    · refine ⟨hs (by omega) h₂'.1, (vxSize_complexGauge_le hA.le q β Φ fun x hx ↦
        hu x (hqY (enl_mono q (by omega) hx))).trans_lt ?_⟩
      exact (mul_lt_mul_of_pos_left h₂.2 hA).trans_le hγ
    · exact Set.mem_univ _

end Domains

/-! ### The functions in two frames -/

namespace ParameterFamilies

variable {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ} {E : ParameterFamilies T hG m n κ}
  {Yc : Set (Tor (ellT T.L T.mT))} {σ : Finset (Tor (ellT T.L T.mT))} {s s' : Tor (ellT T.L T.mT) → ℂ}
  {Φ Φ' : Quad T N} {k k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝔟 𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ} {𝔧 𝔧' : Form1 N (SequenceAverages.N0 T)}

/-- **Two frames of one pair on `Y(σ)` with a complex transition** (Core, the comparison of two
formations after `prop:membership-operation`): the quadruples in the two frames give one pair, the
transition `k'⁻¹k` has values in `Gᶜ` with `‖Ad‖ ≤ 16`, and the first quadruple is admissible for
`γ / 16`. -/
structure AreComplexFrames (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (Φ : Quad T N)
    (k : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Φ' : Quad T N)
    (k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  same : SamePairOn (YSigma (S := T) m n Yc σ) (Φ.gauge k) (Φ'.gauge k')
  mem_complexified : ∀ x ∈ YSigma (S := T) m n Yc σ, (k' x)⁻¹ * k x ∈ G.complexified
  norm_Ad_le : ∀ x ∈ YSigma (S := T) m n Yc σ, ∀ Z : Mat, ‖Ad ((k' x)⁻¹ * k x) Z‖ ≤ 16 * ‖Z‖
  admissible : WalkFamilies.Admissible E.hD E.RW
    (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX (E.γ / 16) E.β) (YSigma (S := T) m n Yc σ) Φ

/-- The first quadruple, transported to the second frame, is a quadruple of `prop:parameter-field`
there, and it is one of the pair of the second quadruple. -/
private theorem AreComplexFrames.exists_transformed (hF : E.AreComplexFrames Yc σ Φ k Φ' k')
    (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ') :
    ∃ Ψ : Quad T N, E.IsDefinedAt Yc σ s Ψ ∧
      AreFramesOn G (YSigma (S := T) m n Yc σ) Φ k Ψ k' ∧
      SamePairOn (YSigma (S := T) m n Yc σ) Ψ Φ' := by
  classical
  obtain ⟨Y, hY⟩ : ∃ Y : Set (Site (SequenceAverages.N0 T)), Y = YSigma (S := T) m n Yc σ := ⟨_, rfl⟩
  obtain ⟨hΦ, hkG, hk, hadm⟩ := hF
  rw [← hY] at hΦ hkG hk hadm ⊢
  obtain ⟨u, hu⟩ : ∃ u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      u = Y.piecewise (fun x ↦ (k' x)⁻¹ * k x) 1 := ⟨_, rfl⟩
  have huY {x : Site (SequenceAverages.N0 T)} (hx : x ∈ Y) : u x = (k' x)⁻¹ * k x :=
    hu ▸ Set.piecewise_eq_of_mem _ _ _ hx
  have huG (x : Site (SequenceAverages.N0 T)) : u x ∈ G.complexified := by
    by_cases hx : x ∈ Y
    · exact huY hx ▸ hkG x hx
    · rw [hu, Set.piecewise_eq_of_notMem _ _ _ hx]
      exact one_mem _
  have huk {x : Site (SequenceAverages.N0 T)} (hx : x ∈ Y) (Z : Mat) : Ad (k' x) (Ad (u x) Z) = Ad (k x) Z := by
    rw [huY hx, ← Ad_mul, mul_inv_cancel_left]
  have hconf {μ : Fin 4} {x : Site (SequenceAverages.N0 T)} (hx : x ∈ Y) (hx' : x + unit _ μ ∈ Y) :
      (Φ.gauge u).U μ x = Φ'.U μ x := by
    have hc : k x * Φ.U μ x * (k (x + unit _ μ))⁻¹ = k' x * Φ'.U μ x * (k' (x + unit _ μ))⁻¹ :=
      hΦ.config μ x hx hx'
    change u x * Φ.U μ x * (u (x + unit _ μ))⁻¹ = _
    rw [huY hx, huY hx']
    calc (k' x)⁻¹ * k x * Φ.U μ x * ((k' (x + unit _ μ))⁻¹ * k (x + unit _ μ))⁻¹
        = (k' x)⁻¹ * (k x * Φ.U μ x * (k (x + unit _ μ))⁻¹) * k' (x + unit _ μ) := by group
      _ = Φ'.U μ x := by rw [hc]; group
  have hΨ : E.IsDefinedAt Yc σ s (Φ.gauge u) := by
    refine h.gauge huG ?_
    rw [← hY]
    exact admissible_QXT_complexGauge (A := 16) (by norm_num) (by linarith only) hadm (hY ▸ h'.adm)
      (fun _ _ hx hx' ↦ hconf hx hx') fun x hx Z ↦ huY hx ▸ hk x hx Z
  have hFr : AreFramesOn G Y Φ k (Φ.gauge u) k' := by
    refine ⟨⟨fun x hx ↦ (huk hx _).symm, fun μ x hx hx' ↦ ⟨?_, (huk hx _).symm⟩,
      fun μ ν x hx _ _ _ ↦ (huk hx _).symm⟩, hkG, hk⟩
    refine (hΦ.config μ x hx hx').trans ?_
    change k' x * Φ'.U μ x * _ = k' x * (Φ.gauge u).U μ x * _
    rw [hconf hx hx']
  refine ⟨Φ.gauge u, hΨ, hFr, fun _ _ ↦ hconf, fun μ x hx ↦ ?_⟩
  have hJ : Ad (k x) (Φ.J μ x) = Ad (k' x) (Φ'.J μ x) := by
    have h₀ := hΦ.entry μ x hx
    rwa [J_gauge, J_gauge] at h₀
  rw [J_gauge]
  change Ad (u x) (Φ.J μ x) = _
  rw [huY hx.1.1, Ad_mul, hJ]
  exact Ad_inv_Ad _ _

/-- **The function `𝓗°` in a frame is the same in two frames of one pair with a complex transition**
(Core, the comparison of two formations after `prop:membership-operation`; `lem:second-entry`(i),
`prop:parameter-field`(iv), (vi)). -/
theorem IsPairFunction.framedField_eq_of_complex (hE : E.IsPairFunction)
    (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hF : E.AreComplexFrames Yc σ Φ k Φ' k')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ'.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallData Yc σ 16 (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallData Yc σ 1 (gaugeRow k'⁻¹ 𝔟')) :
    E.framedField Yc σ s Φ k 𝔟 = E.framedField Yc σ s' Φ' k' 𝔟' := by
  obtain ⟨Ψ, hΨ, hFr, hS⟩ := hF.exists_transformed h h'
  rw [ParameterFamilies.framedField_eq h hΨ hFr (fun _ _ ↦ rfl) hbb h𝔟 h𝔟', framedField, framedField]
  exact congrArg (AdF1 k') (hE.field_eq hΨ h' hS
    (fun μ x hx hx' ↦ hS.config μ x hx hx' ▸ hU μ x hx hx') hs h𝔟' h𝔟' fun _ _ ↦ rfl)

/-- **The function `𝓗_𝔧` with a source in a frame is the same in two frames of one pair with a complex
transition** (Core, the comparison of two formations after `prop:membership-operation`;
`lem:second-entry`(i), `prop:parameter-field`(iv), (vii)). -/
theorem IsPairFunction.framedSourceSolution_eq_of_complex (hE : E.IsPairFunction)
    (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hF : E.AreComplexFrames Yc σ Φ k Φ' k')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ'.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (hj : ∀ μ x, T.ef x ∈ region T m n Yc σ → 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 16 (AdF1 k⁻¹ 𝔧) (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallSource Yc σ s' Φ' 1 (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟')) :
    E.framedSourceSolution Yc σ s Φ k 𝔧 𝔟 = E.framedSourceSolution Yc σ s' Φ' k' 𝔧' 𝔟' := by
  obtain ⟨Ψ, hΨ, hFr, hS⟩ := hF.exists_transformed h h'
  have hS' : SamePairOn (YSigma (S := T) m n Yc σ) Φ' Ψ :=
    ⟨fun μ x hx hx' ↦ (hS.config μ x hx hx').symm, fun μ x hx ↦ (hS.entry μ x hx).symm⟩
  obtain ⟨hsm, hsol⟩ := hE.isSmallSource_and_sourceSolution_eq h' hΨ hS' hU
    (fun c hc ↦ (hs c hc).symm) h𝔟'
  rw [ParameterFamilies.framedSourceSolution_eq h hΨ hFr (fun _ _ ↦ rfl) hj hbb h𝔟 hsm,
    framedSourceSolution, framedSourceSolution]
  exact congrArg (AdF1 k') (hsol _ _ (fun _ _ _ ↦ rfl) hsm fun _ _ ↦ rfl).symm

end ParameterFamilies

end CoreLean.WilsonLoop

end
