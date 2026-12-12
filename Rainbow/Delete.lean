import Rainbow.Return
import Rainbow.Harmonic

/-! At a centre of a large red star, charge the edges in the small
palette to disjoint sets of red or forbidden edges. -/

set_option linter.unusedSectionVars false
open Finset
namespace Rainbow
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {S T X Y : Finset V} {B F : Finset C} {b A h : ℕ} {c : V → V → C}

variable {r : C} {u v : V} {l : ℕ}

lemma charge (H : Caps c S B b A) (hv : v ∈ S) (big : b < (nbr c S {r} v).card)
    {G : Finset C} {K : ℕ}
    (many : ∀ u ∈ nbr c S B v, S.card ≤ K * (nbr c (nbr c S {r} v) G u).card) :
    S.card * (nbr c S B v).card ≤ K * (G.card*A) := by
  let U := nbr c S B v
  let R := nbr c S {r} v
  have nr : r ∉ B := fun hr => not_le_of_gt big (degree_bound H.sym hv (H.small _ hr))
  have hd : Disjoint U R := by
    refine disjoint_left.mpr ?_
    intro u hu he
    exact nr ((mem_singleton.mp (mem_nbr.mp he).2.2) ▸ (mem_nbr.mp hu).2.2)
  have cost := (across H.sym (show U ⊆ S from filter_subset _ _)
    (show R ⊆ S from filter_subset _ _) hd G).trans
    (mass_bound c S G A (fun i _ => H.all i))
  rw [show G.card * (2*A) = 2*(G.card*A) by ring] at cost
  calc
    _ = ∑ _x ∈ U, S.card := by simp [U,mul_comm]
    _ ≤ ∑ x ∈ U, K * (nbr c R G x).card := sum_le_sum many
    _ ≤ K * (G.card*A) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (by omega)

lemma square_delete (H : Caps c S B b A) (bad : ¬ RingIn c S ∅ 4) (size : 100*b < S.card) :
    ∃ v ∈ S, S.card * (nbr c S B v).card ≤ 12*A := by
  obtain ⟨v,hv,r,_,large⟩ := big_star H.sym bad (by decide) (Subset.refl S)
    (t := 0) (by simp [nbr]) (s := (S.card-5)/6) (by have := H.pos; omega)
  let R := nbr c S {r} v
  have hb := H.pos
  have big : b < R.card := by unfold R; omega
  refine ⟨v,hv,?_⟩
  suffices S.card * (nbr c S B v).card ≤ 12 * (({r} : Finset C).card*A) by simpa
  apply charge H hv big
  intro u hu
  obtain ⟨us,vu,d⟩ := mem_nbr.mp hu
  have fd := degree_bound H.sym us (H.small _ d)
  have ne : c v u ≠ r := fun e => not_le_of_gt big (degree_bound H.sym hv (H.small _ (e ▸ d)))
  have lo := low H (show oddSet c S v u r ⊆ S from
    (filter_subset _ _).trans (filter_subset _ _)) (fun _ => square_low H.sym bad hv us vu ne)
  have sub : R ⊆ (nbr c R {r} u ∪ nbr c S {c v u} u) ∪ oddSet c S v u r := by
    intro y hy
    obtain ⟨ys,_,e⟩ := mem_nbr.mp hy
    have uy : u ≠ y := fun z => ne (z.symm ▸ mem_singleton.mp e)
    by_cases i : c u y = r
    · exact mem_union_left _ (mem_union_left _ (mem_nbr.mpr ⟨hy,uy,mem_singleton.mpr i⟩))
    by_cases j : c u y = c v u
    · exact mem_union_left _ (mem_union_right _ (mem_nbr.mpr ⟨ys,uy,mem_singleton.mpr j⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hy,i,j⟩)
  have z := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  change (S.card-5)/6 < R.card at large
  change S.card ≤ 12 * (nbr c R {r} u).card
  omega

lemma forbidden_clean (H : Caps c S B b A) (hf : F.card ≤ h) :
    ∃ T ⊆ S, S.card ≤ T.card + 2*h*b ∧ ∀ x ∈ T, (nbr c T F x).card ≤ b := by
  let T := S.filter fun x => (nbr c S F x).card ≤ b
  have t : T ⊆ S := filter_subset _ _
  refine ⟨T,t,?_,fun x hx => (card_le_card (filter_subset_filter _ t)).trans
    (mem_filter.mp hx).2⟩
  have q : (S \ T).card*b ≤ 2*h*b*b := by
    calc
      _ = ∑ _x ∈ S \ T, b := by simp
      _ ≤ ∑ x ∈ S \ T, (nbr c S F x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨a,e⟩ := mem_sdiff.mp hx
        exact le_of_not_ge (fun w => e (mem_filter.mpr ⟨a,w⟩))
      _ ≤ ∑ x ∈ S, (nbr c S F x).card := sum_le_sum_of_subset sdiff_subset
      _ = mass c S F := (mass_rows c S F).symm
      _ ≤ F.card*(2*A) := mass_bound c S F A (fun i _ => H.all i)
      _ ≤ h*(2*b^2) := Nat.mul_le_mul hf (Nat.mul_le_mul_left _ H.sq)
      _ = _ := by ring
  have z := Nat.le_of_mul_le_mul_right q H.pos
  have w := card_sdiff_add_card_eq_card t
  omega

private lemma slack (hh : 3 ≤ h) (hb : 1 ≤ b) :
    2*h*b + 2*b + 2*h + 2 ≤ 10*h^4*b ∧
    4*h^2*(5*h^2*b + b) ≤ 100*h^4*b := by
  have i : h ≤ h^2 := by nlinarith
  have j : h^2 ≤ h^4 := by nlinarith
  have w := Nat.mul_le_mul_right b (i.trans j)
  have q := Nat.mul_le_mul_right b j
  constructor
  · nlinarith only [w, Nat.mul_le_mul hh hb, Nat.mul_le_mul_right b hh, Nat.mul_le_mul_left h hb]
  · nlinarith only [q,Nat.zero_le (h^2*b)]

lemma find_red (H : Caps c S B b A) (bad : ¬ RingIn c S F l)
    (hl : 3 ≤ l) (lh : l ≤ h) (hf : F.card ≤ h) (size : cutOff h*b < S.card) :
    ∃ v ∈ S, ∃ r ∉ F, S.card < 2*h^2*(nbr c S {r} v).card := by
  obtain ⟨T,t,small,ok⟩ := forbidden_clean H hf
  let s := S.card/(2*h^2)
  have a : (2*(l-3)+4)*s ≤ h^2*s :=
    Nat.mul_le_mul_right _ (by have : 2*(l-3)+4 ≤ 2*h := by omega
                               nlinarith)
  have d : s*(2*h^2) ≤ S.card := Nat.div_mul_le_self _ _
  have z := (slack (hl.trans lh) H.pos).1
  unfold cutOff at size
  have q : (2*(l-3)+4)*s + 2*b + 2*(l-3)+2 < T.card := by
    nlinarith only [small,a,d,z,size, show l-3 ≤ h by omega,Nat.zero_le (h^4*b)]
  obtain ⟨v,hv,r,hr,rn⟩ := big_star H.sym bad hl t ok q
  refine ⟨v,hv,r,hr,?_⟩
  rw [mul_comm]
  have hp : 0 < h := by omega
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*h^2)).mp rn

lemma cycle_delete (H : Caps c S B b A) (bad : ¬ RingIn c S F l)
    (hl : 3 ≤ l) (lh : l ≤ h) (hf : F.card ≤ h)
    (df : Disjoint B F) (size : cutOff h*b < S.card) :
    ∃ v ∈ S, S.card * (nbr c S B v).card ≤ 8*h^3*A := by
  obtain ⟨v,hv,r,hr,large⟩ := find_red H bad hl lh hf size
  let R := nbr c S {r} v
  let T := deep c R F h (l-3)
  have Rs : R ⊆ S := filter_subset _ _
  have hh := hl.trans lh
  have sk := (slack hh H.pos).2
  unfold cutOff at size
  change S.card < 2*h^2*R.card at large
  have big : b < R.card := by
    by_contra! e
    nlinarith only [sk,size,large,Nat.mul_le_mul_left (2*h^2) e,Nat.zero_le (h^2*b),
      Nat.zero_le (h^4*b)]
  have depth : R.card ≤ T.card + 5*h^2*b := by
    apply (deep_loss (H.sub Rs Subset.rfl) hh hf (l-3)).trans
    apply Nat.add_le_add_left
    nlinarith only [Nat.mul_le_mul_right (5*h*b) (show l-3 ≤ h by omega)]
  refine ⟨v,hv,?_⟩
  apply le_trans _ (show 4*h^2*((insert r F).card*A) ≤ 8*h^3*A from by
    have g : (insert r F).card ≤ 2*h := by have := card_insert_le r F; omega
    nlinarith only [Nat.mul_le_mul_right (4*h^2*A) g])
  apply charge H hv big
  intro u hu
  obtain ⟨us,vu,d⟩ := mem_nbr.mp hu
  have fd := degree_bound H.sym us (H.small _ d)
  have ne : c v u ≠ r := fun e => not_le_of_gt big (degree_bound H.sym hv (H.small _ (e ▸ d)))
  have sub : T ⊆ nbr c R (insert r F) u ∪ nbr c S {c v u} u := by
    intro y hy
    have ry := deep_sub c R F h (l-3) hy
    have uy : u ≠ y := fun z => ne (z.symm ▸ mem_singleton.mp (mem_nbr.mp ry).2.2)
    rcases return_forced H.sym bad hl lh hv us vu hr (disjoint_left.mp df d) ne hy with i|i
    · exact mem_union_left _ (mem_nbr.mpr ⟨ry,uy,i⟩)
    exact mem_union_right _ (mem_nbr.mpr ⟨Rs ry,uy,mem_singleton.mpr i⟩)
  have w := (card_le_card sub).trans (card_union_le _ _)
  have u1 : R.card ≤ (nbr c R (insert r F) u).card + (5*h^2*b+b) := by omega
  change S.card ≤ 4*h^2*(nbr c R (insert r F) u).card
  nlinarith only [large,size,sk,Nat.mul_le_mul_left (4*h^2) u1]

end Rainbow
