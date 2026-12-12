import Rainbow.UpperPotential

namespace Rainbow.Cuts

open Real Finset

/-- Repeatedly split off a secondary clique using one large colour.
The secondary cliques add to the reserve. Each has a size that the
original reserve alone can accommodate. -/
theorem grow {k r X x C : ℕ} {e : Money k} {P : Pool k}
    (hr : 64 ≤ r) (hk : r*r ≤ k) (hl : 128*(k:ℝ) ≤ r*(r:ℝ)*log r)
    (hX : 4*k*r ≤ X) (hx : 0 < x) (hxn : x ≤ top k r)
    (hC : k * edges r ≤ C) (hp : ready P C)
    (he : (∑ i, e i) = edges x + C)
    (hg : ∀ i, e i < top k r ∨ big k r ≤ e i)
    (hpot : (big k r : ℝ)*(log X - log x) ≤ 16*(C:ℝ)) :
    add x P e := by
  induction x using Nat.strong_induction_on generalizing C e P with
  | h x ih =>
    by_cases hfinish : k*k ≤ C
    · exact stars hp (.inl hfinish) e he
    have hwide : ¬(x < 16*k ∨ edges x ≤ k*top k r) :=
      fun h => hfinish (progress hr hk hl hX hx hxn h hpot)
    obtain ⟨i,hi⟩ : ∃ i, big k r ≤ e i := by
      by_contra! h
      have hh : (∑ i, e i) ≤ ∑ _ : Fin k, top k r := by
        exact sum_le_sum fun j _ => ((hg j).resolve_right (not_le.mpr (h j))).le
      simp at hh
      omega
    obtain ⟨t,y,hxy,hy,ht,hty,htD,hpay,hgain,hgap⟩ :=
      splitSize hr hk (by omega) hxn hi
    have hnext : ready (add t P) (edges t + C) :=
      stars hp (.inr ((Nat.mul_le_mul_left k htD).trans hC))
    subst x
    apply splitCut hpay
    apply ih y (by omega) hy (by omega) (hC.trans (Nat.le_add_left _ _)) hnext
    · rw [cross] at he
      have := spent hpay
      omega
    · intro j
      by_cases hji : j = i
      · subst j
        simpa [spend] using hgap
      · simpa [spend,hji] using hg j
    · have := save hy ht hgain
      rw [Nat.cast_add (edges t)]
      linarith only [hpot,this]

noncomputable def mass {k : ℕ} (r : ℕ) (e : Money k) :=
  ∑ i, if big k r ≤ e i then e i else 0

theorem mass_le {k r : ℕ} {e : Money k} : mass r e ≤ ∑ i, e i :=
  sum_le_sum fun i _ => by split <;> omega

theorem total_le {k r : ℕ} {e : Money k} :
    (∑ i, e i) ≤ mass r e + k * big k r := by
  have h : (∑ i, e i) ≤ ∑ i, ((if big k r ≤ e i then e i else 0) + big k r) :=
    sum_le_sum fun i _ => by split <;> omega
  simpa [sum_add_distrib,mass] using h

theorem mass_spend {k r d : ℕ} {e : Money k} {i} (hi : e i < big k r) :
    mass r (spend e i d) = mass r e := by
  apply sum_congr rfl
  intro j _
  by_cases hij : j = i
  · subst j
    simp [spend, not_le.mpr hi, not_le.mpr ((Nat.sub_le _ d).trans_lt hi)]
  · simp [spend,hij]

theorem stillLarge {k r x : ℕ} (hk : 1 ≤ k)
    (h : 16*(k*r)*(k*r) ≤ edges x + k * edges r) : 4*k*r ≤ x := by
  have hC : 2*k*edges r ≤ k*r*(k*r) := by
    nlinarith only [congrArg (fun z : ℕ => k*z) (twice r),
      Nat.mul_le_mul_left (k*r*r) hk,Nat.zero_le (k*r)]
  by_contra! h'
  nlinarith only [Nat.mul_self_lt_mul_self h',h,twice x,hC,Nat.zero_le (k*r*(k*r)),Nat.zero_le x]

/-- Use only the initially small balances, stopping once each is below
the initial order. This leaves all the large balances available. -/
theorem trim {k r x : ℕ} {e : Money k}
    (hr : 64 ≤ r) (hk : r*r ≤ k) (hl : 128*(k:ℝ) ≤ r*(r:ℝ)*log r)
    (hxn : x ≤ top k r) (he : (∑ i, e i) = edges x + k * edges r)
    (hm : 16*(k*r)*(k*r) ≤ mass r e) :
    add x (many k r emptyPool) e := by
  induction x using Nat.strong_induction_on generalizing e with
  | h x ih =>
    have hk' : 1 ≤ k := by nlinarith
    have hx := stillLarge hk' ((hm.trans mass_le).trans_eq he)
    have hx' : 0 < x := by nlinarith
    by_cases hg : ∀ i, e i < top k r ∨ big k r ≤ e i
    · apply grow hr hk hl hx hx' hxn le_rfl (clusters k r) he hg
      simp
      positivity
    push_neg at hg
    obtain ⟨i,hi,hi'⟩ := hg
    cases x with
    | zero => omega
    | succ x =>
      have hpay : x ≤ e i := by omega
      apply star hpay
      apply ih x (by omega) (by omega)
      · have := spent hpay
        rw [stepEdges] at he
        omega
      · rwa [mass_spend hi']

/-- Split k equal cliques off a clique on 8kr vertices. -/
theorem reserve {k r : ℕ}
    (hr : 64 ≤ r) (hk : r*r ≤ k) (hl : 128*(k:ℝ) ≤ r*(r:ℝ)*log r)
    (m p : ℕ) (hmp : m+p=k) :
    ready (add ((7*k+m)*r) (many p r (emptyPool (k := k))))
      (edges ((7*k+m)*r) + p*edges r) := by
  have hkr : 1 ≤ k*r := by nlinarith
  induction m generalizing p with
  | zero =>
    have : p=k := by omega
    subst p
    intro e he
    rw [add_zero] at he ⊢
    apply trim hr hk hl (by unfold top; nlinarith) he
    have h := total_le (e := e) (r := r)
    unfold big at h
    nlinarith only [h,he,twice (7*k*r),Nat.zero_le (k*edges r),
      Nat.mul_le_mul_left (k*r) hkr,Nat.zero_le (k*r)]
  | succ m ih =>
    intro e he
    rw [← add_assoc,Nat.succ_mul] at he ⊢
    let y := (7*k+m)*r
    have hy : 7*(k*r) ≤ y := by unfold y; nlinarith
    have hy' : 0 < y := by omega
    have hpay : k*(y*r) < ∑ i, e i := by
      change (∑ i, e i) = edges (y+r) + p*edges r at he
      nlinarith only [twice (y+r),he,Nat.zero_le (p*edges r),
        Nat.mul_le_mul_left y hy, Nat.mul_le_mul_left y (show 1 ≤ r by omega),
        Nat.mul_le_mul_left r (show 1 ≤ r by omega),hy',Nat.zero_le (k*r*y)]
    obtain ⟨i, hi⟩ := afford hpay
    apply splitCut (Nat.le_of_succ_le hi)
    apply ih (p+1) (by omega)
    have := spent (Nat.le_of_succ_le hi)
    rw [cross] at he
    rw [Nat.succ_mul p (edges r)]
    unfold y at this ⊢
    omega

theorem exactOrder {k r : ℕ}
    (hr : 64 ≤ r) (hk : r*r ≤ k) (hl : 128*(k:ℝ) ≤ r*(r:ℝ)*log r) :
    ready (Plan (k := k) (top k r)) (edges (top k r)) := by
  intro e he
  have h := reserve hr hk hl k 0 (by omega)
  rw [show 7*k+k = 8*k by omega,zero_mul,add_zero] at h
  obtain ⟨f,g,hf,hg,hh⟩ := h e he
  change g = 0 at hg
  have : e = f := by funext j; simpa [hg] using hh j
  rwa [this]

theorem extend {k m n : ℕ} (hm : 2*k < m) (hn : m ≤ n)
    (hp : ready (Plan (k := k) m) (edges m)) :
    ready (Plan (k := k) n) (edges n) := by
  induction n, hn using Nat.le_induction with
  | base => exact hp
  | succ x hmx ih =>
    intro e he
    rw [stepEdges] at he
    have hpay : k*x < ∑ i, e i := by
      nlinarith [twice x]
    obtain ⟨i,hi⟩ := afford hpay
    have h : x ≤ e i := by omega
    have p := ih (spend e i x) (by have := spent h; omega)
    have h' := Plan.join i p (Plan.single (k := k) (show 1 ≤ 1 by decide))
    simpa only [Pi.zero_apply,add_zero,mul_one,refund h] using h'

end Rainbow.Cuts
