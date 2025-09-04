#let theorem(t) = {
  text(weight: "regular", size: 0.95em, "Theorem: " + t)
}

#let init(doc, num_levels) = {
  import "@preview/numbly:0.1.0": numbly
  set heading(numbering: numbly(
    "{1}",
    "Level {2}/" + str(num_levels) + ":",
  ))

  import "@preview/codly:1.3.0": *
  show: codly-init.with()
  import "@preview/codly-languages:0.1.8": *
  codly(languages: codly-languages)

  doc
}
