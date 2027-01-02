module

public import CoreLean.VW3b2
public import CoreLean.WilsonLoop.Core.CutSourceRegion
public import CoreLean.WilsonLoop.Core.ParameterFamilySecondEntry
public import CoreLean.WilsonLoop.Core.ParameterFieldAtOne
public import CoreLean.WilsonLoop.Core.SourceFieldAtOne

/-!
# Two frames of one pair with a complex transition

The fields with parameters are formed at a quadruple `(U, K, ψ, p)` and returned from its frame.
By `ParameterFamilySecondEntry` they do not depend on the frame if the transition of the two frames
has values in `G`.  The frames of the second and the third link of a chain contain the
transformations of the links, and for two formations of one complex pair these differ by a
transformation with values in `Gᶜ`.  Here the transition is complex, with `‖Ad_u‖ ≤ 16`.

The first quadruple is transported by the transition `u`.  Its configuration is then that of the
second quadruple, so that the conditions on the configuration hold.  The bounds of the
three forms grow at most by the factor `16`, since the transports in the Hölder quotients change
with the configuration.  It is therefore enough that the first quadruple is admissible for `γ / 16`.

The pairs need to agree only on the part of `Y(σ)` in a set `W_p` which contains the enlarged cubes of
the walks: a pair of the chain is given on the support of its label, and off it each formation
continues it by its own gauge field.  The terms of the operators are compared walk by walk, since a
second entry is read only at interior bonds of the cubes of a walk.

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
  {Wp : Set (Site (SequenceAverages.N0 T))}

/-- **Two frames of one pair on `Y(σ) ∩ W_p` with a complex transition** (Core, the comparison of two
formations after `prop:membership-operation`): the quadruples in the two frames give one pair, the
transition `k'⁻¹k` has values in `Gᶜ` with `‖Ad‖ ≤ 16`, and the first quadruple is admissible for
`γ / 16`. -/
structure AreComplexFrames (E : ParameterFamilies T hG m n κ) (Yc : Set (Tor (ellT T.L T.mT)))
    (σ : Finset (Tor (ellT T.L T.mT))) (Wp : Set (Site (SequenceAverages.N0 T))) (Φ : Quad T N)
    (k : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Φ' : Quad T N)
    (k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  same : SamePairOn (YSigma (S := T) m n Yc σ ∩ Wp) (Φ.gauge k) (Φ'.gauge k')
  mem_complexified : ∀ x ∈ YSigma (S := T) m n Yc σ ∩ Wp, (k' x)⁻¹ * k x ∈ G.complexified
  norm_Ad_le : ∀ x ∈ YSigma (S := T) m n Yc σ ∩ Wp, ∀ Z : Mat,
    ‖Ad ((k' x)⁻¹ * k x) Z‖ ≤ 16 * ‖Z‖
  admissible : WalkFamilies.Admissible E.hD E.RW
    (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX (E.γ / 16) E.β) (YSigma (S := T) m n Yc σ) Φ

/-! ### What the functions read -/

/-- The set `W_p` contains the enlarged cubes of the walks. -/
private abbrev ContainsCubes (E : ParameterFamilies T hG m n κ)
    (Wp : Set (Site (SequenceAverages.N0 T))) : Prop :=
  ∀ q : Cube T E.hM E.hR, (toDomainsDirichlet T E.hM E.hR E.hD).InD q → ∀ r ≤ E.RW, enl q (r + 9) ⊆ Wp

/-- The sites of `Z(σ)` lie in `Y(σ)` and in the cubes of the walks. -/
private theorem mem_of_mem_ZSigma (hW : ContainsCubes E Wp) {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∈ ZSigma E.hD m n Yc σ) : x ∈ YSigma (S := T) m n Yc σ ∩ Wp := by
  obtain ⟨q, hq, hqY, hxq⟩ : ∃ q : Cube T E.hM E.hR, (toDomainsDirichlet T E.hM E.hR E.hD).InD q ∧
      enl q 9 ⊆ YSigma (S := T) m n Yc σ ∧ x ∈ enl q 4 := ZSigma_site hx
  have hx₉ : x ∈ enl q 9 := enl_mono q (by norm_num) hxq
  exact ⟨hqY hx₉, hW q hq 0 (Nat.zero_le _) hx₉⟩

/-- The functions read the source and the data on `Z(σ)`. -/
private theorem sourceSolution_congr_data (hj : ∀ μ x, T.ef x ∈ ZSigma E.hD m n Yc σ → 𝔧 μ x = 𝔧' μ x)
    (hb : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c = 𝔟' c) :
    E.sourceSolution Yc σ s Φ 𝔧 𝔟 = E.sourceSolution Yc σ s Φ 𝔧' 𝔟' := by
  have h₁ : rowsOf (ZSigma E.hD m n Yc σ) 𝔟 = rowsOf (ZSigma E.hD m n Yc σ) 𝔟' :=
    funext fun c ↦ hb c.val c.prop
  have h₂ : E.force Yc σ s Φ 𝔧 = E.force Yc σ s Φ 𝔧' := E.force_congr_source hj
  rw [sourceSolution, sourceSolution, h₁, h₂]

/-- The functions read the parameters on `σ`. -/
private theorem sourceSolution_congr_parameters (hs : ∀ c ∈ σ, s c = s' c) :
    E.sourceSolution Yc σ s Φ 𝔧 𝔟 = E.sourceSolution Yc σ s' Φ 𝔧 𝔟 := by
  have h : (fun c : σ ↦ s c) = fun c : σ ↦ s' c := funext fun c ↦ hs c c.prop
  unfold sourceSolution force operators
  rw [h]

/-- The functions vanish off `Z(σ)`. -/
private theorem sourceSolution_apply_eq_zero_of_notMem {x : Site (SequenceAverages.N0 T)}
    (hx : T.ef x ∉ ZSigma E.hD m n Yc σ) (μ : Fin 4) :
    (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val μ x = 0 :=
  by_contra fun h ↦ hx (space_ne_zero_mem (E.sourceSolution Yc σ s Φ 𝔧 𝔟) h)

/-! ### A quadruple with the configuration `1` off the cubes -/

section Cut

variable {V : Config N (SequenceAverages.N0 T)}

/-- **The configuration of a quadruple may be changed off `Y(σ) ∩ W_p`**: the quadruple with the
configuration `V` is a quadruple of the functions again, and the change is made in two steps, first
off `Y(σ)` and then off `W_p`. -/
private theorem exists_cut (hW : ContainsCubes E Wp) (h : E.IsDefinedAt Yc σ s Φ)
    (hV : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
      V μ x = Φ.U μ x) :
    E.IsDefinedAt Yc σ s ⟨V, Φ.K, Φ.ψ, Φ.p⟩ ∧
      ∃ V₁ : Config N (SequenceAverages.N0 T), E.IsDefinedAt Yc σ s ⟨V₁, Φ.K, Φ.ψ, Φ.p⟩ ∧
        Φ.EqOn ⟨V₁, Φ.K, Φ.ψ, Φ.p⟩ (YSigma (S := T) m n Yc σ) ∧
        (⟨V₁, Φ.K, Φ.ψ, Φ.p⟩ : Quad T N).EqOn ⟨V, Φ.K, Φ.ψ, Φ.p⟩ Wp := by
  classical
  have hVQ : (⟨V, Φ.K, Φ.ψ, Φ.p⟩ : Quad T N).EqOn Φ (YSigma (S := T) m n Yc σ ∩ Wp) :=
    ⟨fun _ _ ↦ rfl, fun μ x hx hx' ↦ ⟨hV μ x hx hx', rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
  refine ⟨⟨h.cells, h.norm_lt, h.lie, h.skew, admissible_QXT_eqOn_cubes G _ _ _ _ _ h.adm hVQ
    fun q r hq hr hY ↦ Set.subset_inter hY (hW q hq r hr)⟩, ?_⟩
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : Config N (SequenceAverages.N0 T), ∀ μ x, V₁ μ x =
      if x ∈ YSigma (S := T) m n Yc σ ∧ x + unit _ μ ∈ YSigma (S := T) m n Yc σ then Φ.U μ x else V μ x :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hΦ₁ : Φ.EqOn ⟨V₁, Φ.K, Φ.ψ, Φ.p⟩ (YSigma (S := T) m n Yc σ) :=
    ⟨fun _ _ ↦ rfl, fun μ x hx hx' ↦ ⟨((hV₁ μ x).trans (ite_eq_left ⟨hx, hx'⟩)).symm, rfl⟩,
      fun _ _ _ _ _ _ _ ↦ rfl⟩
  refine ⟨V₁, ⟨h.cells, h.norm_lt, h.lie, h.skew, admissible_QXT_eqOn G _ _ _ _ _ h.adm hΦ₁.symm⟩, hΦ₁,
    fun _ _ ↦ rfl, fun μ x hx hx' ↦ ⟨?_, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
  change V₁ μ x = V μ x
  rw [hV₁]
  split_ifs with hY
  · exact (hV μ x ⟨hY.1, hx⟩ ⟨hY.2, hx'⟩).symm
  · rfl

/-- The function `𝓗°` does not change with the configuration off `Y(σ) ∩ W_p`. -/
private theorem field_cut (hW : ContainsCubes E Wp) (h : E.IsDefinedAt Yc σ s Φ)
    (hV : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
      V μ x = Φ.U μ x) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) :
    E.field Yc σ s Φ 𝔟 = E.field Yc σ s ⟨V, Φ.K, Φ.ψ, Φ.p⟩ 𝔟 := by
  obtain ⟨hd, V₁, hd₁, h₁, h₂⟩ := exists_cut hW h hV
  exact (field_congr h hd₁ h₁ (fun _ _ ↦ rfl) h𝔟 h𝔟 fun _ _ ↦ rfl).trans
    (field_congr_of_enl_subset hW hd₁ hd h₂ (fun _ _ ↦ rfl) h𝔟 h𝔟 fun _ _ ↦ rfl)

/-- The function with a source and the smallness of its source term do not change with the
configuration off `Y(σ) ∩ W_p`. -/
private theorem sourceSolution_cut (hW : ContainsCubes E Wp) (h : E.IsDefinedAt Yc σ s Φ)
    (hV : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
      V μ x = Φ.U μ x) (h𝔟 : E.IsSmallSource Yc σ s Φ 1 𝔧 𝔟) :
    (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val =
      (E.sourceSolution Yc σ s ⟨V, Φ.K, Φ.ψ, Φ.p⟩ 𝔧 𝔟).val := by
  obtain ⟨hd, V₁, hd₁, h₁, h₂⟩ := exists_cut hW h hV
  have hpre : T.ef ⁻¹' latSupport T (YSigma (S := T) m n Yc σ ∩ Wp) = YSigma (S := T) m n Yc σ ∩ Wp :=
    Set.ext fun _ ↦ ef_mem_latSupport
  have hf₁ : E.force Yc σ s Φ 𝔧 = E.force Yc σ s ⟨V₁, Φ.K, Φ.ψ, Φ.p⟩ 𝔧 :=
    force_congr h hd₁ h₁ (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl
  have hf₂ : E.force Yc σ s ⟨V₁, Φ.K, Φ.ψ, Φ.p⟩ 𝔧 = E.force Yc σ s ⟨V, Φ.K, Φ.ψ, Φ.p⟩ 𝔧 :=
    force_congr_of_enl_subset hW hd₁ hd h₂
  -- the norm of the source term reads the configuration on `Y(σ) ∩ W_p`
  have hsmall {Ψ : Quad T N} (hf : E.force Yc σ s Φ 𝔧 = E.force Yc σ s Ψ 𝔧)
      (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
        Ψ.U μ x = Φ.U μ x) : E.IsSmallSource Yc σ s Ψ 1 𝔧 𝔟 := by
    refine ⟨h𝔟.mem, le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (mul_nonneg zero_le_one (Real.exp_pos _).le)) h𝔟.le⟩
    rw [← hf]
    have hA : formP (latSupport T (YSigma (S := T) m n Yc σ ∩ Wp)) (E.force Yc σ s Φ 𝔧).val =
        (E.force Yc σ s Φ 𝔧).val := by
      funext μ x
      unfold formP
      split
      · rfl
      · next hx => exact (by_contra fun hne ↦ hx (ef_mem_latSupport.2 (mem_of_mem_ZSigma hW
          (space_ne_zero_mem (E.force Yc σ s Φ 𝔧) (Ne.symm hne)))))
    have key : landauFieldNorm Ψ.U (fun _ ↦ 1)
        (formP (latSupport T (YSigma (S := T) m n Yc σ ∩ Wp)) (E.force Yc σ s Φ 𝔧).val) ≤
          landauFieldNorm Φ.U (fun _ ↦ 1) (E.force Yc σ s Φ 𝔧).val :=
      landauFieldNorm_formP_le (hD := E.hD) (RW := E.RW)
        (C := latSupport T (YSigma (S := T) m n Yc σ ∩ Wp))
        (fun q hq r hr hY ↦ Or.inl (hpre.symm ▸ Set.subset_inter hY (hW q hq r hr)))
        (fun x i hx hx' ↦ hU i x (ef_mem_latSupport.1 hx) (ef_mem_latSupport.1 hx')) _
    rwa [hA] at key
  have hs₁ : E.IsSmallSource Yc σ s ⟨V₁, Φ.K, Φ.ψ, Φ.p⟩ 1 𝔧 𝔟 :=
    hsmall hf₁ fun μ x hx hx' ↦ ((h₁.2.1 μ x hx.1 hx'.1).1).symm
  have hs₂ : E.IsSmallSource Yc σ s ⟨V, Φ.K, Φ.ψ, Φ.p⟩ 1 𝔧 𝔟 := hsmall (hf₁.trans hf₂) hV
  exact (sourceSolution_congr h hd₁ h₁ (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h𝔟 hs₁ fun _ _ ↦ rfl).trans
    (congrArg Subtype.val (sourceSolution_congr_of_enl_subset hW hd₁ hd h₂ hs₁ hs₂))

end Cut

/-! ### Two quadruples with one configuration -/

section Common

variable {V : Config N (SequenceAverages.N0 T)} {K K' : Form2 N (SequenceAverages.N0 T)}
  {ψ ψ' : Form0 N (SequenceAverages.N0 T)} {p p' : Form1 N (SequenceAverages.N0 T)}

/-- The function `𝓗°` at two quadruples with one configuration, whose second entries agree at the
interior bonds of `Y(σ) ∩ W_p`. -/
private theorem IsPairFunction.field_eq_of_common (hE : E.IsPairFunction) (hW : ContainsCubes E Wp)
    (hV : ∀ μ x, V μ x ∈ G.complexified) (h : E.IsDefinedAt Yc σ s ⟨V, K, ψ, p⟩)
    (h' : E.IsDefinedAt Yc σ s ⟨V, K', ψ', p'⟩)
    (hJ : ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ ∩ Wp) μ x →
      (⟨V, K', ψ', p'⟩ : Quad T N).J μ x = (⟨V, K, ψ, p⟩ : Quad T N).J μ x) :
    E.field Yc σ s ⟨V, K, ψ, p⟩ 𝔟 = E.field Yc σ s ⟨V, K', ψ', p'⟩ 𝔟 := by
  have key (𝔠 : LBond T → Mat) : (E.solution Yc σ s ⟨V, K, ψ, p⟩ 𝔠).val =
      (E.solution Yc σ s ⟨V, K', ψ', p'⟩ 𝔠).val :=
    (congrArg Subtype.val (paramField_rep_congr hG hE.three_le E.le_top Yc σ hE.H hE.H₀ hE.Gt E.a₃ E.a₅
      (fun c ↦ s c) (Φ := ⟨V, K, ψ, p⟩) (Φ' := ⟨V, K', ψ', p'⟩)
      (W := YSigma (S := T) m n Yc σ ∩ Wp) (Wa := YSigma (S := T) m n Yc σ)
      ⟨hV, fun _ _ _ ↦ h.skew _ _ _⟩ ⟨hV, fun _ _ _ ↦ h'.skew _ _ _⟩ rfl
      (fun q r hq hr hY ↦ Set.subset_inter hY (hW q hq r hr)) subset_rfl h.adm h'.adm hJ
      (rowsOf _ 𝔠))).symm
  rw [field, field, key 𝔟, key 0]

/-- The function with a source at two such quadruples. -/
private theorem IsPairFunction.sourceSolution_eq_of_common (hE : E.IsPairFunction)
    (hW : ContainsCubes E Wp) (hV : ∀ μ x, V μ x ∈ G.complexified)
    (h : E.IsDefinedAt Yc σ s ⟨V, K, ψ, p⟩) (h' : E.IsDefinedAt Yc σ s ⟨V, K', ψ', p'⟩)
    (hJ : ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ ∩ Wp) μ x →
      (⟨V, K', ψ', p'⟩ : Quad T N).J μ x = (⟨V, K, ψ, p⟩ : Quad T N).J μ x) :
    E.sourceSolution Yc σ s ⟨V, K', ψ', p'⟩ 𝔧 𝔟 = E.sourceSolution Yc σ s ⟨V, K, ψ, p⟩ 𝔧 𝔟 := by
  have hgood {I : Type} (ω : I → RWalk E.hD E.RW) (ι : I)
      (hι : walkParam m n Yc (extendParam σ fun c ↦ s c) (ω ι) ≠ 0) :
      WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
          (ω ι).X ⟨V, K, ψ, p⟩ ∧
        WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
          (ω ι).X ⟨V, K', ψ', p'⟩ ∧ GridMaps.JAgree (ω ι).X ⟨V, K, ψ, p⟩ ⟨V, K', ψ', p'⟩ := by
    have hX : (ω ι).X ⊆ YSigma (S := T) m n Yc σ := walkParam_sub_YSigma E.le_top (ω ι) hι
    have hXW : (ω ι).X ⊆ YSigma (S := T) m n Yc σ ∩ Wp := fun y hy ↦ by
      obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 hy
      exact ⟨hX hy, hW c.1 ((ω ι).mem c hc).1 c.2 ((ω ι).mem c hc).2 hyc⟩
    exact ⟨h.adm.mono hX, h'.adm.mono hX, fun μ x hsix ↦ hJ μ x (six_interior hXW hsix)⟩
  have hOk : VOk G (⟨V, K, ψ, p⟩ : Quad T N) := ⟨hV, fun _ _ _ ↦ h.skew _ _ _⟩
  have hOk' : VOk G (⟨V, K', ψ', p'⟩ : Quad T N) := ⟨hV, fun _ _ _ ↦ h'.skew _ _ _⟩
  have hops : E.operators Yc σ s ⟨V, K', ψ', p'⟩ = E.operators Yc σ s ⟨V, K, ψ, p⟩ := by
    unfold operators paramTripleOps
    rw [opParam_congr_proper hE.H m n Yc _ hOk hOk' rfl fun ι hι ↦ hgood E.ωH ι hι,
      opParam_congr_proper hE.H₀ m n Yc _ hOk hOk' rfl fun ι hι ↦ hgood E.ω₀ ι hι,
      opParam_congr_proper hE.Gt m n Yc _ hOk hOk' rfl fun ι hι ↦ hgood E.ωT ι hι]
  have hf : E.force Yc σ s ⟨V, K', ψ', p'⟩ 𝔧 = E.force Yc σ s ⟨V, K, ψ, p⟩ 𝔧 := by
    rw [force, force, hops]
  have hJ' : AgreeOnBonds (ZSigma E.hD m n Yc σ) (retainedTripleSource V (K, ψ, p))
      (retainedTripleSource V (K', ψ', p')) := fun μ x hx ↦
    hJ μ x (Z_bond_interior_cubes hE.three_le
      (fun q hq hY ↦ Set.subset_inter hY (hW q hq 0 (Nat.zero_le _))) hx)
  unfold operators at hops
  unfold sourceSolution paramFieldSrc
  rw [hf, hops]
  exact tripleSolCan_congr_source_on hG _ V hJ' _ E.a₃ E.a₅ _ _

end Common

/-! ### The transition -/

/-- The first quadruple, transported to the second frame by a transformation `u` with values in `Gᶜ`
which is `k'⁻¹k` on `Y(σ) ∩ W_p`, is a quadruple of `prop:parameter-field` there, and with the second
quadruple it has one pair on this set. -/
private theorem AreComplexFrames.exists_transformed (hF : E.AreComplexFrames Yc σ Wp Φ k Φ' k')
    (hW : ContainsCubes E Wp) (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ') :
    ∃ u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ x ∈ YSigma (S := T) m n Yc σ ∩ Wp, u x = (k' x)⁻¹ * k x) ∧ (∀ x, u x ∈ G.complexified) ∧
      (∀ x (Z : Mat), ‖Ad (u x) Z‖ ≤ 16 * ‖Z‖) ∧ E.IsDefinedAt Yc σ s (Φ.gauge u) ∧
      SamePairOn (YSigma (S := T) m n Yc σ ∩ Wp) (Φ.gauge u) Φ' := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (Site (SequenceAverages.N0 T)), Q = YSigma (S := T) m n Yc σ ∩ Wp := ⟨_, rfl⟩
  obtain ⟨hΦ, hkG, hk, hadm⟩ := hF
  rw [← hQ] at hΦ hkG hk ⊢
  obtain ⟨u, hu⟩ : ∃ u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      u = Q.piecewise (fun x ↦ (k' x)⁻¹ * k x) 1 := ⟨_, rfl⟩
  have huQ {x : Site (SequenceAverages.N0 T)} (hx : x ∈ Q) : u x = (k' x)⁻¹ * k x :=
    hu ▸ Set.piecewise_eq_of_mem _ _ _ hx
  have hu₁ {x : Site (SequenceAverages.N0 T)} (hx : x ∉ Q) : u x = 1 :=
    hu ▸ Set.piecewise_eq_of_notMem _ _ _ hx
  have huG (x : Site (SequenceAverages.N0 T)) : u x ∈ G.complexified := by
    by_cases hx : x ∈ Q
    · exact huQ hx ▸ hkG x hx
    · exact hu₁ hx ▸ one_mem _
  have hu₁₆ (x : Site (SequenceAverages.N0 T)) (Z : Mat) : ‖Ad (u x) Z‖ ≤ 16 * ‖Z‖ := by
    by_cases hx : x ∈ Q
    · exact huQ hx ▸ hk x hx Z
    · rw [hu₁ hx, Ad_one]
      linarith only [norm_nonneg Z]
  have hconf {μ : Fin 4} {x : Site (SequenceAverages.N0 T)} (hx : x ∈ Q) (hx' : x + unit _ μ ∈ Q) :
      (Φ.gauge u).U μ x = Φ'.U μ x := by
    have hc : k x * Φ.U μ x * (k (x + unit _ μ))⁻¹ = k' x * Φ'.U μ x * (k' (x + unit _ μ))⁻¹ :=
      hΦ.config μ x hx hx'
    change u x * Φ.U μ x * (u (x + unit _ μ))⁻¹ = _
    rw [huQ hx, huQ hx']
    calc (k' x)⁻¹ * k x * Φ.U μ x * ((k' (x + unit _ μ))⁻¹ * k (x + unit _ μ))⁻¹
        = (k' x)⁻¹ * (k x * Φ.U μ x * (k (x + unit _ μ))⁻¹) * k' (x + unit _ μ) := by group
      _ = Φ'.U μ x := by rw [hc]; group
  refine ⟨u, fun _ ↦ huQ, huG, hu₁₆, h.gauge huG fun q r hq hr hY ↦ ?_, fun _ _ ↦ hconf, fun μ x hx ↦ ?_⟩
  · have hsub : enl q (r + 9) ⊆ Q := hQ ▸ Set.subset_inter hY (hW q hq r hr)
    exact admissible_QXT_complexGauge (A := 16) (by norm_num) (by linarith only) (hadm.mono hY)
      (h'.adm.mono hY) (fun _ _ hx hx' ↦ hconf (hsub hx) (hsub hx')) (fun x _ Z ↦ hu₁₆ x Z) q r hq hr
      subset_rfl
  · have hJ : Ad (k x) (Φ.J μ x) = Ad (k' x) (Φ'.J μ x) := by
      have h₀ := hΦ.entry μ x hx
      rwa [J_gauge, J_gauge] at h₀
    rw [J_gauge]
    change Ad (u x) (Φ.J μ x) = _
    rw [huQ hx.1.1, Ad_mul, hJ]
    exact Ad_inv_Ad _ _

omit [NeZero N] in
/-- The transform to the frame `k'` and by `k'` of a form which vanishes off the set on which `u` is
the transition. -/
private theorem AdF1_transition {Q : Set (Site (SequenceAverages.N0 T))}
    {u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x ∈ Q, u x = (k' x)⁻¹ * k x) {A : Form1 N (SequenceAverages.N0 T)}
    (hA : ∀ x ∉ Q, ∀ μ, A μ x = 0) : AdF1 k' (AdF1 u A) = AdF1 k A := by
  funext μ x
  change Ad (k' x) (Ad (u x) (A μ x)) = Ad (k x) (A μ x)
  by_cases hx : x ∈ Q
  · rw [hu x hx, ← Ad_mul, mul_inv_cancel_left]
  · rw [hA x hx μ]
    simp only [Ad, mul_zero, zero_mul]

omit [NeZero N] in
/-- The value in the second frame, by the transition, of a value in the first. -/
private theorem Ad_transition {x : Site (SequenceAverages.N0 T)}
    {u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : u x = (k' x)⁻¹ * k x)
    (X : Mat) : Ad (u x) (Ad (k⁻¹ x) X) = Ad (k'⁻¹ x) X := by
  rw [hu, ← Ad_mul, Pi.inv_apply, Pi.inv_apply, mul_assoc, mul_inv_cancel, mul_one]

/-- **The function `𝓗°` in a frame is the same in two frames of one pair with a complex transition**
(Core, the comparison of two formations after `prop:membership-operation`; `lem:second-entry`(i),
`prop:parameter-field`(iv), (vi)).  The pairs agree on the part of `Y(σ)` in a set `W_p` which
contains the enlarged cubes of the walks, and the data on `Z(σ)`. -/
theorem IsPairFunction.framedField_eq_of_complex (hE : E.IsPairFunction)
    (hW : ∀ q : Cube T E.hM E.hR, (toDomainsDirichlet T E.hM E.hR E.hD).InD q → ∀ r ≤ E.RW,
      enl q (r + 9) ⊆ Wp)
    (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hF : E.AreComplexFrames Yc σ Wp Φ k Φ' k')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
      Φ'.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallData Yc σ 16 (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallData Yc σ 1 (gaugeRow k'⁻¹ 𝔟')) :
    E.framedField Yc σ s Φ k 𝔟 = E.framedField Yc σ s' Φ' k' 𝔟' := by
  classical
  obtain ⟨u, huQ, huG, hu₁₆, hΨ, hS⟩ := hF.exists_transformed hW h h'
  obtain ⟨V, hV⟩ : ∃ V : Config N (SequenceAverages.N0 T), ∀ μ x, V μ x =
      if x ∈ YSigma (S := T) m n Yc σ ∩ Wp ∧ x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp then Φ'.U μ x
        else 1 := ⟨_, fun _ _ ↦ rfl⟩
  have hVG (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : V μ x ∈ G.complexified := by
    rw [hV]
    split_ifs with hx
    exacts [hU μ x hx.1 hx.2, one_mem _]
  have hV' : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
      V μ x = Φ'.U μ x := fun μ x hx hx' ↦ (hV μ x).trans (ite_eq_left ⟨hx, hx'⟩)
  have hVΨ : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
      V μ x = (Φ.gauge u).U μ x := fun μ x hx hx' ↦ (hV' μ x hx hx').trans (hS.config μ x hx hx').symm
  have h'' : E.IsDefinedAt Yc σ s Φ' := ⟨h.cells, h.norm_lt, h'.lie, h'.skew, h'.adm⟩
  have hJ : ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ ∩ Wp) μ x →
      (⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ : Quad T N).J μ x =
        (⟨V, (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p⟩ : Quad T N).J μ x := fun μ x hx ↦ by
    have e₁ : (⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ : Quad T N).J μ x = Φ'.J μ x :=
      quadJ_congr_interior hx (fun ν y hy hy' ↦ hV' ν y hy hy') rfl rfl rfl
    have e₂ : (⟨V, (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p⟩ : Quad T N).J μ x = (Φ.gauge u).J μ x :=
      quadJ_congr_interior hx (fun ν y hy hy' ↦ hVΨ ν y hy hy') rfl rfl rfl
    rw [e₁, e₂, hS.entry μ x hx]
  have hdata : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ →
      gaugeRow u (gaugeRow k⁻¹ 𝔟) c = gaugeRow k'⁻¹ 𝔟' c := fun c hc ↦ by
    have hcQ : BlockFormDirichlet.LayerBump.initialFine T c ∈ YSigma (S := T) m n Yc σ ∩ Wp :=
      mem_of_mem_ZSigma hW (by rwa [BlockFormDirichlet.LayerBump.ef_initialFine])
    rw [gaugeRow, gaugeRow, gaugeRow, Ad_transition (huQ _ hcQ), hbb c hc]
  have hsol {Ψ : Quad T N} (𝔠 : LBond T → Mat) :
      E.solution Yc σ s Ψ 𝔠 = E.solution Yc σ s' Ψ 𝔠 := sourceSolution_congr_parameters hs
  have hfield : E.field Yc σ s (Φ.gauge u) (gaugeRow u (gaugeRow k⁻¹ 𝔟)) =
      E.field Yc σ s' Φ' (gaugeRow k'⁻¹ 𝔟') :=
    calc E.field Yc σ s (Φ.gauge u) (gaugeRow u (gaugeRow k⁻¹ 𝔟))
        = E.field Yc σ s ⟨V, (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p⟩
            (gaugeRow u (gaugeRow k⁻¹ 𝔟)) := field_cut hW hΨ hVΨ (h𝔟.gauge huG hu₁₆)
      _ = E.field Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ (gaugeRow u (gaugeRow k⁻¹ 𝔟)) :=
          hE.field_eq_of_common hW hVG (exists_cut hW hΨ hVΨ).1 (exists_cut hW h'' hV').1 hJ
      _ = E.field Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ (gaugeRow k'⁻¹ 𝔟') := by
          have e : E.solution Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ (gaugeRow u (gaugeRow k⁻¹ 𝔟)) =
              E.solution Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ (gaugeRow k'⁻¹ 𝔟') :=
            sourceSolution_congr_data (fun _ _ _ ↦ rfl) hdata
          rw [field, field, e]
      _ = E.field Yc σ s Φ' (gaugeRow k'⁻¹ 𝔟') := (field_cut hW h'' hV' h𝔟').symm
      _ = E.field Yc σ s' Φ' (gaugeRow k'⁻¹ 𝔟') := by rw [field, field, hsol, hsol]
  rw [framedField, framedField, ← hfield, field_gauge h hΨ huG hu₁₆ h𝔟]
  refine (AdF1_transition huQ fun x hx μ ↦ ?_).symm
  have hx' : T.ef x ∉ ZSigma E.hD m n Yc σ := fun hz ↦ hx (mem_of_mem_ZSigma hW hz)
  change (E.solution Yc σ s Φ (gaugeRow k⁻¹ 𝔟)).val μ x - (E.solution Yc σ s Φ 0).val μ x = 0
  rw [solution, solution, sourceSolution_apply_eq_zero_of_notMem hx', sourceSolution_apply_eq_zero_of_notMem hx',
    sub_zero]

/-- **The function `𝓗_𝔧` with a source in a frame is the same in two frames of one pair with a complex
transition** (Core, the comparison of two formations after `prop:membership-operation`;
`lem:second-entry`(i), `prop:parameter-field`(iv), (vii)).  The pairs agree on the part of `Y(σ)` in a
set `W_p` which contains the enlarged cubes of the walks, and the sources and the data on `Z(σ)`. -/
theorem IsPairFunction.framedSourceSolution_eq_of_complex (hE : E.IsPairFunction)
    (hW : ∀ q : Cube T E.hM E.hR, (toDomainsDirichlet T E.hM E.hR E.hD).InD q → ∀ r ≤ E.RW,
      enl q (r + 9) ⊆ Wp)
    (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hF : E.AreComplexFrames Yc σ Wp Φ k Φ' k')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
      Φ'.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (hj : ∀ μ x, T.ef x ∈ ZSigma E.hD m n Yc σ → 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 16 (AdF1 k⁻¹ 𝔧) (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallSource Yc σ s' Φ' 1 (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟')) :
    E.framedSourceSolution Yc σ s Φ k 𝔧 𝔟 = E.framedSourceSolution Yc σ s' Φ' k' 𝔧' 𝔟' := by
  classical
  obtain ⟨u, huQ, huG, hu₁₆, hΨ, hS⟩ := hF.exists_transformed hW h h'
  obtain ⟨V, hV⟩ : ∃ V : Config N (SequenceAverages.N0 T), ∀ μ x, V μ x =
      if x ∈ YSigma (S := T) m n Yc σ ∩ Wp ∧ x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp then Φ'.U μ x
        else 1 := ⟨_, fun _ _ ↦ rfl⟩
  have hVG (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) : V μ x ∈ G.complexified := by
    rw [hV]
    split_ifs with hx
    exacts [hU μ x hx.1 hx.2, one_mem _]
  have hV' : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
      V μ x = Φ'.U μ x := fun μ x hx hx' ↦ (hV μ x).trans (ite_eq_left ⟨hx, hx'⟩)
  have hVΨ : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ ∩ Wp → x + unit _ μ ∈ YSigma (S := T) m n Yc σ ∩ Wp →
      V μ x = (Φ.gauge u).U μ x := fun μ x hx hx' ↦ (hV' μ x hx hx').trans (hS.config μ x hx hx').symm
  have h'' : E.IsDefinedAt Yc σ s Φ' := ⟨h.cells, h.norm_lt, h'.lie, h'.skew, h'.adm⟩
  have hJ : ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ ∩ Wp) μ x →
      (⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ : Quad T N).J μ x =
        (⟨V, (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p⟩ : Quad T N).J μ x := fun μ x hx ↦ by
    have e₁ : (⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ : Quad T N).J μ x = Φ'.J μ x :=
      quadJ_congr_interior hx (fun ν y hy hy' ↦ hV' ν y hy hy') rfl rfl rfl
    have e₂ : (⟨V, (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p⟩ : Quad T N).J μ x = (Φ.gauge u).J μ x :=
      quadJ_congr_interior hx (fun ν y hy hy' ↦ hVΨ ν y hy hy') rfl rfl rfl
    rw [e₁, e₂, hS.entry μ x hx]
  have hdata : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc σ →
      gaugeRow u (gaugeRow k⁻¹ 𝔟) c = gaugeRow k'⁻¹ 𝔟' c := fun c hc ↦ by
    have hcQ : BlockFormDirichlet.LayerBump.initialFine T c ∈ YSigma (S := T) m n Yc σ ∩ Wp :=
      mem_of_mem_ZSigma hW (by rwa [BlockFormDirichlet.LayerBump.ef_initialFine])
    rw [gaugeRow, gaugeRow, gaugeRow, Ad_transition (huQ _ hcQ), hbb c hc]
  have hsource : ∀ μ x, T.ef x ∈ ZSigma E.hD m n Yc σ →
      AdF1 u (AdF1 k⁻¹ 𝔧) μ x = AdF1 k'⁻¹ 𝔧' μ x := fun μ x hx ↦ by
    change Ad (u x) (Ad (k⁻¹ x) (𝔧 μ x)) = Ad (k'⁻¹ x) (𝔧' μ x)
    rw [Ad_transition (huQ x (mem_of_mem_ZSigma hW hx)), hj μ x hx]
  have h𝔟'' : E.IsSmallSource Yc σ s Φ' 1 (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟') := by
    have hf : E.force Yc σ s Φ' (AdF1 k'⁻¹ 𝔧') = E.force Yc σ s' Φ' (AdF1 k'⁻¹ 𝔧') :=
      force_congr h'' h' ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ hs
        fun _ _ _ ↦ rfl
    exact ⟨h𝔟'.mem, by rw [hf]; exact h𝔟'.le⟩
  have hsol : (E.sourceSolution Yc σ s (Φ.gauge u) (AdF1 u (AdF1 k⁻¹ 𝔧)) (gaugeRow u (gaugeRow k⁻¹ 𝔟))).val =
      (E.sourceSolution Yc σ s' Φ' (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟')).val :=
    calc (E.sourceSolution Yc σ s (Φ.gauge u) (AdF1 u (AdF1 k⁻¹ 𝔧)) (gaugeRow u (gaugeRow k⁻¹ 𝔟))).val
        = (E.sourceSolution Yc σ s ⟨V, (Φ.gauge u).K, (Φ.gauge u).ψ, (Φ.gauge u).p⟩
            (AdF1 u (AdF1 k⁻¹ 𝔧)) (gaugeRow u (gaugeRow k⁻¹ 𝔟))).val :=
          sourceSolution_cut hW hΨ hVΨ (h𝔟.gauge h hΨ huG hu₁₆)
      _ = (E.sourceSolution Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩
            (AdF1 u (AdF1 k⁻¹ 𝔧)) (gaugeRow u (gaugeRow k⁻¹ 𝔟))).val :=
          congrArg Subtype.val (hE.sourceSolution_eq_of_common hW hVG (exists_cut hW hΨ hVΨ).1
            (exists_cut hW h'' hV').1 hJ).symm
      _ = (E.sourceSolution Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟')).val := by
          rw [sourceSolution_congr_data hsource hdata]
      _ = (E.sourceSolution Yc σ s Φ' (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟')).val :=
          (sourceSolution_cut hW h'' hV' h𝔟'').symm
      _ = (E.sourceSolution Yc σ s' Φ' (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟')).val := by
          rw [sourceSolution_congr_parameters hs]
  rw [framedSourceSolution, framedSourceSolution, ← hsol, sourceSolution_gauge h hΨ huG hu₁₆ h𝔟]
  exact (AdF1_transition huQ fun x hx μ ↦ sourceSolution_apply_eq_zero_of_notMem
    (fun hz ↦ hx (mem_of_mem_ZSigma hW hz)) μ).symm

end ParameterFamilies

end CoreLean.WilsonLoop

end
