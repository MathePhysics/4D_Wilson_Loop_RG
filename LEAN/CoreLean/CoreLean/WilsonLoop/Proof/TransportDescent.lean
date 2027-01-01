module

public import CoreLean.WilsonLoop.GaugeGroup.RepresentationExtension
public import CoreLean.WilsonLoop.Proof.TransportTensorGauge

/-!
# Transports at a moved configuration depend on its link matrices only

The transport `UnitaryRep.transportC` is defined for a presentation `e^{iB¹}⋯e^{iBᵐ}U` of a complex
configuration, while [WL] evaluates `π(𝐔(γ))` at the configuration `𝐔` itself.  The two agree: the
links of such a configuration lie in the Zariski closure of `G`, and the transport along a bond is
the extension of `π` to this group (`UnitaryRep.extension`), at the oriented link.  Hence two
presentations with the same links on the bonds of a path have the same transport along it.

## Main definitions

* `CoreLean.WilsonLoop.UnitaryRep.extensionOrZero`: the extension of `π` to the Zariski closure of
  `G`, continued by `0` to all invertible matrices.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.bondTransportC_eq_of_extension`: the oriented link is in the
  Zariski closure of `G` and the transport along the bond is the extension of `π` there.
* `CoreLean.WilsonLoop.UnitaryRep.transportC_eq_prod_of_extension`: the transport along a path is
  the ordered product of the extension at the oriented links.
* `CoreLean.WilsonLoop.UnitaryRep.transportC_eq_of_eqOn`: it does not depend on the presentation.
* `CoreLean.WilsonLoop.GField.prod_expU_Ad_mul_smul`: the links of the transformed presentation
  are those of the gauge transform.
* `CoreLean.WilsonLoop.UnitaryRep.transportC_eq_conj_of_eqOn_gauge`: for any presentation of a
  gauge transform of the configuration it is the conjugated transport.

## Implementation notes

The hypotheses are on the positive bonds which carry the bonds of the path, so the statements
apply to a configuration known on a set of bonds only.  The moves need not be small, and `G` need
not be connected.

## References

* [WL] `eq:covariance-law`, `lem:tensor-size`, `eq:group-product`, `lem:new-insertions`,
  `lem:complexified-covariance`.
* Supplement `def:letters`(i).
-/

@[expose] public section

open Matrix.GeneralLinearGroup CoreLean.LatticePaths

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The links of the transformed presentation**: `e^{iR(v)B¹}⋯e^{iR(v)Bᵐ}U^v` is the gauge
transform `v(x) 𝐔(μ,x) v(x + e_μ)⁻¹` of `𝐔 = e^{iB¹}⋯e^{iBᵐ}U` ([WL] `eq:covariance-law`). -/
theorem GField.prod_expU_Ad_mul_smul {N n : ℕ} {G : GaugeGroup N} (U : GField G n)
    (Bs : List (Form1 N n)) (v : GaugeTransform G.carrier n) (μ : Fin 4) (x : Site n) :
    ((Bs.map fun B μ x ↦ Ad (v x) (B μ x)).map fun B ↦ expU (Complex.I • B μ x)).prod *
        (v • U).toConfig μ x =
      v x * ((Bs.map fun B ↦ expU (Complex.I • B μ x)).prod * U.toConfig μ x) *
        (v (x + unit n μ) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ := by
  induction Bs with
  | nil => simp [GaugeTransform.smul_apply, mul_assoc]
  | cons B Bs ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc] at ih ⊢
    rw [ih, ← Ad_smul, ← expU_conj]
    group

namespace UnitaryRep

variable {N n d : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (π : UnitaryRep G d)

/-! ### The extension as a function of all invertible matrices -/

/-- The extension of `π` to the Zariski closure of `G`, continued by `0` to all invertible
matrices.  Nothing is claimed about it off the closure. -/
def extensionOrZero : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin d) (Fin d) ℂ :=
  Function.extend Subtype.val π.extension 0

@[simp]
theorem extensionOrZero_coe (g : zariskiClosure G.carrier) :
    π.extensionOrZero g = π.extension g :=
  Subtype.val_injective.extend_apply _ _ g

/-! ### Links -/

variable (hG : G.LieInput)

/-- **The transport along a positive bond is the extension of `π` at the link matrix**
`e^{iB¹}⋯e^{iBᵐ}U`, which lies in the Zariski closure of `G` for moves with values in `𝔤^c`
there. -/
theorem exists_linkTransportC_eq_extension (U : GField G n) (Bs : List (Form1 N n)) (μ : Fin 4)
    (x : Site n) (hBs : ∀ B ∈ Bs, B μ x ∈ G.lieC) :
    ∃ h : (Bs.map fun B ↦ expU (Complex.I • B μ x)).prod * U.toConfig μ x ∈
        zariskiClosure G.carrier,
      π.linkTransportC hG U Bs μ x = π.extension ⟨_, h⟩ := by
  induction Bs with
  | nil =>
    refine ⟨by simpa using le_zariskiClosure _ (U μ x).2, ?_⟩
    simp [linkTransportC]
  | cons B Bs ih =>
    obtain ⟨h, ih⟩ := ih fun B' hB' ↦ hBs B' (List.mem_cons_of_mem _ hB')
    have hB := hBs B List.mem_cons_self
    have hexp : expU (Complex.I • B μ x) ∈ zariskiClosure G.carrier :=
      G.complexified_le_zariskiClosure (GaugeGroup.expU_I_smul_mem_complexified hB)
    refine ⟨by simpa [mul_assoc] using mul_mem hexp h, ?_⟩
    calc π.linkTransportC hG U (B :: Bs) μ x
        = π.complexExp hG (B μ x) * π.linkTransportC hG U Bs μ x := by
          simp [linkTransportC, mul_assoc]
      _ = π.extension (⟨_, hexp⟩ * ⟨_, h⟩) := by
          rw [map_mul, π.extension_expU hG hB hexp, ih]
      _ = _ := congrArg π.extension (Subtype.ext (by simp [mul_assoc]))

variable {π} in
/-- **The transport along a bond is a function of the oriented link** `V(b)` of the configuration
`V = e^{iB¹}⋯e^{iBᵐ}U` ([WL] `lem:tensor-size`, Supplement `def:letters`(i)).  The link lies in the
Zariski closure of `G`, and the transport is the value there of any function `T` which agrees with
the extension of `π` on this group.  The presentation is used at the positive bond carrying `b`
only. -/
theorem bondTransportC_eq_of_extension [NeZero n]
    {T : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin d) (Fin d) ℂ}
    (hT : ∀ g : zariskiClosure G.carrier, T g = π.extension g)
    (U : GField G n) (Bs : List (Form1 N n)) (V : Config N n) (b : Bond n)
    (hBs : ∀ B ∈ Bs, B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hV : V b.posCoord.1 b.posCoord.2 =
      (Bs.map fun B ↦ expU (Complex.I • B b.posCoord.1 b.posCoord.2)).prod *
        U.toConfig b.posCoord.1 b.posCoord.2) :
    V.val b ∈ zariskiClosure G.carrier ∧ π.bondTransportC hG U Bs b = T (V.val b) := by
  obtain ⟨x, μ, _ | _⟩ := b
  · simp only [Bond.posCoord_mk_false] at hBs hV
    obtain ⟨h, hlink⟩ := π.exists_linkTransportC_eq_extension hG U Bs _ _ hBs
    simp only [← hV] at h hlink
    have hval : V.val ⟨x, μ, false⟩ = (V μ (x - unit n μ))⁻¹ := by simp [Config.val]
    rw [hval]
    refine ⟨inv_mem h, ?_⟩
    have hinv : π.linkTransportCInv hG U Bs μ (x - unit n μ) = π.extension ⟨_, h⟩⁻¹ := by
      refine left_inv_eq_right_inv (π.linkTransportCInv_mul hG U Bs μ _) ?_
      rw [hlink, ← map_mul, mul_inv_cancel, map_one]
    simpa [bondTransportC] using hinv.trans (hT _).symm
  · simp only [Bond.posCoord_mk_true] at hBs hV
    obtain ⟨h, hlink⟩ := π.exists_linkTransportC_eq_extension hG U Bs _ _ hBs
    simp only [← hV] at h hlink
    have hval : V.val ⟨x, μ, true⟩ = V μ x := by simp [Config.val]
    rw [hval]
    exact ⟨h, by simpa [bondTransportC] using hlink.trans (hT _).symm⟩

/-! ### Paths -/

variable {π} in
/-- **The transport along a path is the ordered product of the extension of `π` at the oriented
links** of the configuration `V` ([WL] `eq:group-product`, `lem:new-insertions`: the transports as
functions of the point of the space of the step), for every presentation `e^{iB¹}⋯e^{iBᵐ}U` of `V`
on the bonds of the path. -/
theorem transportC_eq_prod_of_extension [NeZero n]
    {T : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin d) (Fin d) ℂ}
    (hT : ∀ g : zariskiClosure G.carrier, T g = π.extension g)
    (U : GField G n) (Bs : List (Form1 N n)) (V : Config N n) (p : List (Bond n))
    (hBs : ∀ b ∈ p, ∀ B ∈ Bs, B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hV : ∀ b ∈ p, V b.posCoord.1 b.posCoord.2 =
      (Bs.map fun B ↦ expU (Complex.I • B b.posCoord.1 b.posCoord.2)).prod *
        U.toConfig b.posCoord.1 b.posCoord.2) :
    π.transportC hG U Bs p = (p.map fun b ↦ T (V.val b)).prod :=
  congrArg List.prod <| List.map_congr_left fun b hb ↦
    (bondTransportC_eq_of_extension hG hT U Bs V b (hBs b hb) (hV b hb)).2

/-- **The transport does not depend on the presentation**: two presentations with the same link
matrices on the bonds of a path give the same transport along it ([WL] `lem:new-insertions`,
Supplement `def:letters`(i)). -/
theorem transportC_eq_of_eqOn [NeZero n] (U U' : GField G n) (Bs Bs' : List (Form1 N n))
    (p : List (Bond n))
    (hBs : ∀ b ∈ p, ∀ B ∈ Bs, B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hBs' : ∀ b ∈ p, ∀ B ∈ Bs', B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (h : ∀ b ∈ p, (Bs.map fun B ↦ expU (Complex.I • B b.posCoord.1 b.posCoord.2)).prod *
        U.toConfig b.posCoord.1 b.posCoord.2 =
      (Bs'.map fun B ↦ expU (Complex.I • B b.posCoord.1 b.posCoord.2)).prod *
        U'.toConfig b.posCoord.1 b.posCoord.2) :
    π.transportC hG U Bs p = π.transportC hG U' Bs' p := by
  have key := transportC_eq_prod_of_extension hG π.extensionOrZero_coe
    (V := fun μ x ↦ (Bs.map fun B ↦ expU (Complex.I • B μ x)).prod * U.toConfig μ x) (p := p)
  exact (key U Bs hBs fun _ _ ↦ rfl).trans (key U' Bs' hBs' h).symm

/-! ### Gauge transformations -/

/-- **Covariance of the transport for independent presentations** ([WL] `eq:covariance-law`, used
for the transports in the proof of `lem:new-insertions`): if the links of `e^{iB'¹}⋯e^{iB'ˡ}U'` on
the bonds of a path from `x` to `y` are those of `𝐔^v`, `𝐔 = e^{iB¹}⋯e^{iBᵐ}U`, then its transport
along the path is `π(v(x)) π(𝐔(γ)) π(v(y))⁻¹`.  The second presentation need not be the transform
of the first, as it is in `UnitaryRep.transportC_gauge`. -/
theorem transportC_eq_conj_of_eqOn_gauge [NeZero n] {x y : Site n} {p : List (Bond n)}
    (hp : IsPathFromTo x p y) (v : GaugeTransform G.carrier n) (U U' : GField G n)
    (Bs Bs' : List (Form1 N n))
    (hBs : ∀ b ∈ p, ∀ B ∈ Bs, B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hBs' : ∀ b ∈ p, ∀ B ∈ Bs', B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (h : ∀ b ∈ p, (Bs'.map fun B ↦ expU (Complex.I • B b.posCoord.1 b.posCoord.2)).prod *
        U'.toConfig b.posCoord.1 b.posCoord.2 =
      v b.posCoord.2 * ((Bs.map fun B ↦ expU (Complex.I • B b.posCoord.1 b.posCoord.2)).prod *
        U.toConfig b.posCoord.1 b.posCoord.2) *
        (v (b.posCoord.2 + unit n b.posCoord.1) : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹) :
    π.transportC hG U' Bs' p =
      (π.toGL (v x) : Matrix (Fin d) (Fin d) ℂ) * π.transportC hG U Bs p *
        (↑(π.toGL (v y))⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
  rw [← π.transportC_gauge hG U v hp hBs]
  refine π.transportC_eq_of_eqOn hG U' (v • U) Bs' _ p hBs' (fun b hb ↦ ?_) fun b hb ↦
    (h b hb).trans (GField.prod_expU_Ad_mul_smul U Bs v _ _).symm
  exact List.forall_mem_map.2 fun B hB ↦ G.Ad_mem_lieC_of_mem_carrier (v _).2 (hBs b hb B hB)

end UnitaryRep

end CoreLean.WilsonLoop
