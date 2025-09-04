#let chapter(name) = {
  line(start: (0%, 5%), end: (8.5in, 5%), stroke: (thickness: 2pt))

  heading(text(size: 24pt, name))

  include ("src/" + name + ".typ")
  counter(heading).update(1)
}

#chapter("1. Tutorial World")
#chapter("2. Addition World")
#chapter("3. Multiplication World")
#chapter("4. Power World")
#chapter("5. Implication World")
#chapter("6. Algorithm World")
#chapter("7. Advanced Addition World")
#chapter("8. LEQ World")
#chapter("9. Advanced Multiplication World")
